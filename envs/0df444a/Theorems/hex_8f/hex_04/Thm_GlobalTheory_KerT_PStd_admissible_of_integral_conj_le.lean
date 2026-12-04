-- Prove2me | Theorems.hex_8f.hex_04.Thm_GlobalTheory_KerT_PStd_admissible_of_integral_conj_le
-- name    : GlobalTheory.KerT.PStd.admissible_of_integral_conj_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:28:09.137504+00:00
-- url     : https://prove2.me/theorems/8f04dcb0-54df-5ccb-9a1a-76c099431d74
-- title:
--   PStd: admissible of integral conj le
-- statement:
--   The PStd construction uses the admissible of integral conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulEqOfUnif.lean#L147-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulEqOfUnif.lean#L147-L180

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {I : Type} [Fintype I] (emb : I → E →+* K) {n : ℕ}

theorem GlobalTheory.KerT.PStd.admissible_of_integral_conj_le {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ) (σ : K →+* Ω)
    (w : HeightOneSpectrum (𝓞 K)) (hσ : ∀ x : K, v (σ x) ≤ 1 ↔ w.valuation K x ≤ 1) (τ : I) (P : HeightOneSpectrum (𝓞 E))
    (hP : ∀ s : 𝓞 E, RingOfIntegers.mapRingHom (emb τ) s ∈ w.asIdeal → s ∈ P.asIdeal) {a b : ℕ}
    {L : Submodule (𝓞 E) (Fin a → E)} {L' : Submodule (𝓞 E) (Fin b → E)} (A : Matrix (Fin a) (Fin b) E)
    (hA : ∀ y ∈ L', A *ᵥ y ∈ localization₂ P.asIdeal L) (c : Ω) (hc : v c ≤ 1) :
    ∀ y ∈ extLat v σ (tauLat emb τ L'), (Matrix.of fun α β => c * σ (emb τ (A α β))) *ᵥ y ∈ extLat v σ (tauLat emb τ L) := by sorry
