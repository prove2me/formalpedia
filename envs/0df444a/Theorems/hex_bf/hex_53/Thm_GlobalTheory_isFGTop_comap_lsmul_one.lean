-- Prove2me | Theorems.hex_bf.hex_53.Thm_GlobalTheory_isFGTop_comap_lsmul_one
-- name    : GlobalTheory.isFGTop_comap_lsmul_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:25.508418+00:00
-- url     : https://prove2.me/theorems/bf536c68-89e3-5637-ae34-80c6683bc88b
-- title:
--   Global Theory: is FGTop comap lsmul one
-- statement:
--   The Global Theory construction uses the is FGTop comap lsmul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFGTopPPowInverseLattice.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFGTopPPowInverseLattice.lean#L24-L45

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFGTopPPowInverseLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
open Formalism.NG (KO)
open GlobalTheory

theorem GlobalTheory.isFGTop_comap_lsmul_one : ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)],
    PadicCoeff p O → FracTop O → ∀ n : ℕ,
    IsFGTop O ((1 : Submodule O (FractionRing O)).comap (LinearMap.lsmul O _ ((p : O) ^ n))) := by sorry
