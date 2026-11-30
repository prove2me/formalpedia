-- Prove2me | Theorems.hex_66.hex_45.Thm_GlobalTheory_EtaleSub_exists_sub_of_tie
-- name    : GlobalTheory.EtaleSub.exists_sub_of_tie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:04:14.401794+00:00
-- url     : https://prove2.me/theorems/6645b046-08d3-5df0-af77-1549fdafa0a8
-- title:
--   Etale Sub: exists sub of tie
-- statement:
--   The Etale Sub construction uses the exists sub of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FaithfullyFlatOfTie.lean#L291-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FaithfullyFlatOfTie.lean#L291-L337

import Mathlib
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Definitions.hex_79.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatOfTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.EtaleExact TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)

theorem GlobalTheory.EtaleSub.exists_sub_of_tie [IsDomain O] [IsPrincipalIdealRing O]
    (hff : letI := E.ioE.toRingHom.toAlgebra; Module.FaithfullyFlat W.EE RW)
    (hs : ∀ y, ∃ b, φR b - b = y)
    (hI : ∀ I : Ideal RW, (∀ x ∈ I, φR x ∈ I) → I ≤ Ideal.span {x | x ∈ I ∧ φR x = x})
    (T : LocLat G Qp LL O) (hfix : ∀ b, TWmap φR T b = b → ∃ t : ↥T.L.T, b = (1 : RW) ⊗ₜ[O] t)
    (D' : Submodule W.EE (W.DD T)) (hφ : ∀ x ∈ D', W.φD T x ∈ D')
    (hγ : ∀ g, ∀ x ∈ D', W.γD T g x ∈ D') :
    ∃ (T' : LocLat G Qp LL O) (ι : LatHom T'.L T.L), Function.Injective ι.f ∧
      LinearMap.range (W.map ι) = D' := by sorry
