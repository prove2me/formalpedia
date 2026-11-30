-- Prove2me | Theorems.hex_b3.hex_e1.Thm_GlobalTheory_LocElem_mulSub_open
-- name    : GlobalTheory.LocElem.mulSub_open
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:50:11.570733+00:00
-- url     : https://prove2.me/theorems/b3e1cd69-e373-5434-9fca-20ed88c1069c
-- title:
--   Loc Elem: mul Sub open
-- statement:
--   The Loc Elem construction uses the mul Sub open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCohomologySevenElementaryFacts.lean#L38-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCohomologySevenElementaryFacts.lean#L38-L82

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_9e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntegersFiniteExtGoodCoefficientRing
import Definitions.hex_d2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCohomologySevenElementaryFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT NumberField IsDedekindDomain ReciprocityTheory.Gal ReciprocityTheory.ChartRestriction.T2
open GlobalTheory GlobalTheory.LocElem

theorem GlobalTheory.LocElem.mulSub_open {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
    {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (hM : IsFGTop O M) (hO : PadicCoeff p O) {a : O} (ha : a ≠ 0) :
    IsOpen ((mulSub a M : Submodule O M) : Set M) := by sorry
