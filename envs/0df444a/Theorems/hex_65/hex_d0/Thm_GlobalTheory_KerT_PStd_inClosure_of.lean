-- Prove2me | Theorems.hex_65.hex_d0.Thm_GlobalTheory_KerT_PStd_inClosure_of
-- name    : GlobalTheory.KerT.PStd.inClosure_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:28:13.347396+00:00
-- url     : https://prove2.me/theorems/65d04079-8648-53f0-b5f7-ff9f9ede73db
-- title:
--   PStd: in Closure of
-- statement:
--   The PStd construction uses the in Closure of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulEqOfUnif.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulEqOfUnif.lean#L76-L94

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPDelAtrEqLocPNabAtr
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_f5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubHalfRankInt
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_b1.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulEqOfUnif
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.PStd
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis admitted InClosure extLat ptTable detFac)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (InIntClosure Induces adj suppP StdAtT)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (UnramOver StdOver)
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.KerT.PStd.inClosure_of {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ_[p]) {I : Type} [Fintype I] {a b : ℕ}
    (lam : I → DomWeight a) (s' : I → ℤ) (M : I → Submodule (𝓞 K) (Fin a → K)) (MW : I → Submodule (𝓞 K) (Fin b → K))
    (κ : K) (J : (DVar I a b →₀ ℕ) → K) {H : Type} {Sup : Set H} (ap : H → I → Matrix (Fin a) (Fin b) ℂ_[p])
    {Ms : Set (DVar I a b →₀ ℕ)} (hM : ∀ m, InDeg lam s' m → m ∈ Ms)
    (hadm : ∀ x ∈ Sup, admitted (NormedField.valuation (K := ℂ_[p])) ι M MW (ap x))
    (h : InIntClosure Sup (fun x m => ι κ * ptTable (ap x) m) Ms fun m => ι (J m)) :
    InClosure (NormedField.valuation (K := ℂ_[p])) ι lam s' M MW κ J := by sorry
