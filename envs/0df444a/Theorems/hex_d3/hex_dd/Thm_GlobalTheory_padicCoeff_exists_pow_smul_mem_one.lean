-- Prove2me | Theorems.hex_d3.hex_dd.Thm_GlobalTheory_padicCoeff_exists_pow_smul_mem_one
-- name    : GlobalTheory.padicCoeff_exists_pow_smul_mem_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:51.050508+00:00
-- url     : https://prove2.me/theorems/d3ddc926-4aa9-4d40-999b-75aeb8696840
-- title:
--   Global Theory: padic Coeff exists pow smul mem one
-- statement:
--   The Global Theory construction uses the padic Coeff exists pow smul mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowPSmulMemOneFractionRing.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowPSmulMemOneFractionRing.lean#L8-L29

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowPSmulMemOneFractionRing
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

theorem GlobalTheory.padicCoeff_exists_pow_smul_mem_one :
    ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O],
    PadicCoeff p O → ∀ y : FractionRing O,
    ∃ n, y ∈ (1 : Submodule O (FractionRing O)).comap (LinearMap.lsmul O _ ((p : O) ^ n)) := by sorry
