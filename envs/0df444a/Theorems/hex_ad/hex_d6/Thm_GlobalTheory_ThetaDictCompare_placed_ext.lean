-- Prove2me | Theorems.hex_ad.hex_d6.Thm_GlobalTheory_ThetaDictCompare_placed_ext
-- name    : GlobalTheory.ThetaDictCompare.placed_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:40:55.380685+00:00
-- url     : https://prove2.me/theorems/add6244d-8699-5e6d-956c-a8b9b686f46c
-- title:
--   Theta Dict Compare: placed ext
-- statement:
--   The Theta Dict Compare construction uses the placed ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThetaDictionaryComparison.lean#L146-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ThetaDictionaryComparison.lean#L146-L155

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ArchimedeanCocycleCharacter
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueClassSumOfSeriesTotal
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaDictionaryComparison
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.ThetaDictCompare.placed_ext {ι₀ : Type} {S₀ : Finset (Plc E)} {J₀ : Subgroup (UA E n)} {h₀ : ι₀ → UA E n} {lam₀ : J₀ →* c.Fˣ}
    (hr : IsRepSystem S₀ J₀ h₀) (hio : Function.Injective io) {f f' : UA E n → T}
    (hf : IsPlaced c dd lam₀ io f) (hf' : IsPlaced c dd lam₀ io f') (e : ∀ i, f (h₀ i) = f' (h₀ i)) : f = f' := by sorry
