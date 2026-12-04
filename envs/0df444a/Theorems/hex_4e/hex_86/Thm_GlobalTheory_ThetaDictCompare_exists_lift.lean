-- Prove2me | Theorems.hex_4e.hex_86.Thm_GlobalTheory_ThetaDictCompare_exists_lift
-- name    : GlobalTheory.ThetaDictCompare.exists_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:19:24.158686+00:00
-- url     : https://prove2.me/theorems/4e86ab99-d8b6-5572-b248-7223b88d84c9
-- title:
--   Theta Dict Compare: exists lift
-- statement:
--   The Theta Dict Compare construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThetaDictionaryComparison.lean#L159-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThetaDictionaryComparison.lean#L159-L172

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ArchimedeanCocycleCharacter
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueClassSumOfSeriesTotal
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaDictionaryComparison
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_FrameLift_exists_lift
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaDictCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD NumberField
open Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight GlobalTheory.IndefiniteRowSideFullHecke.ArchimedeanCocycleCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {D : D7} {V : HSp D} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r} {σ : c.F →+* ℂ}
  {dict : GA D V → Σ k, Frame ((U σ).X k).Ψ r} {mu : GA D V → ℂ} {xi : ℝ}
  {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ}
  {T : Type} [AddCommGroup T] [Module c.F T] {io : T →ₗ[c.F] MvPolynomial (LtN Dw n) c.F}
  {Tup : Type} {d : Tup → DeltaDat Xo c n} {ι : Tup → Type} [∀ t, Fintype (ι t)] {vol : Tup → ℚ}
  {J : Tup → Subgroup (UA E n)} {h : ∀ t, ι t → UA E n} {N : ∀ t, ι t → ℕ} {ep : Tup → UA E n → ℂ}
  {cξ : Tup → Rul Xo c} {φ : Tup → (Fin n → ConjQ Dw l) → c.F} {φδ : ∀ t, (Fin n → LaJ Xo c (d t)) → c.F}
  {dd : (E →+* ℂ) → ℤ} {lam : ∀ t, J t →* c.Fˣ} {thB : Tup → (UA E n → T) → GA D V → ℂ}
  {q₁ : ℕ} {S : Tup → Finset (Plc E)}
omit [∀ t, Fintype (ι t)]

theorem GlobalTheory.ThetaDictCompare.exists_lift (hr : ∀ t, IsRepSystem (S t) (J t) (h t)) (hio : Function.Injective io)
    (hinv : ∀ t f, IsPlaced c dd (lam t) io f → ∀ γ ∈ GQ V, ∀ g, thB t f (γ * g) = thB t f g) :
    ∃ thA : ∀ t, (ι t → T) → AutQ V → ℂ, ∀ t f, IsPlaced c dd (lam t) io f →
      ∀ g, thB t f g = thA t (fun i => f (h t i)) (Quotient.mk _ g) := by sorry
