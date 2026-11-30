-- Prove2me | Theorems.hex_98.hex_35.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_CX
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_Pol_CX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:32:55.948136+00:00
-- url     : https://prove2.me/theorems/9835ddf0-637b-5e99-8d8a-922fc97c2686
-- title:
--   Standard Monomial Space: hom Pol CX
-- statement:
--   The Standard Monomial Space construction uses the hom Pol CX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L542-L559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L542-L559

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
open Classical

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_Pol_CX (R : Type) [CommRing R] {ι : Type} {n : ℕ} (a : R) (l : ι) (c : Fin n) :
    (C a * X (l, c) : MvPolynomial (ι × Fin n) R) ∈ Pol R n (fun i => if i = l then 1 else 0) := by sorry
