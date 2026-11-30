-- Prove2me | Theorems.hex_5f.hex_82.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lowest_degree_map_of_injective
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lowest_degree_map_of_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:24:55.210129+00:00
-- url     : https://prove2.me/theorems/5f82d346-1f5b-565c-b485-d37adda16910
-- title:
--   Standard Monomial Space: lowest degree map of injective
-- statement:
--   The Standard Monomial Space construction uses the lowest degree map of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L146-L149

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R R' : Type} [CommRing R] [CommRing R']

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lowest_degree_map_of_injective [IsDomain R'] (f : R →+* R') (hf : Function.Injective f) {ι : Type} {n : ℕ} [NeZero n]
    (LL : Letters ι) (S : Set ι) (A : MvPolynomial (ι × Fin n) R) :
    lam1S LL S (MvPolynomial.map f A) = lam1S LL S A := by sorry
