-- Prove2me | Theorems.hex_b0.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_mem_supported
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_mem_supported
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:02.647146+00:00
-- url     : https://prove2.me/theorems/b058918f-6b93-59e4-a272-4c3d3abaac47
-- title:
--   Standard Monomial Space: pol Comp mem supported
-- statement:
--   The Standard Monomial Space construction uses the pol Comp mem supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L505-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L505-L508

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_mem_supported (R : Type) [CommRing R] {ι : Type} (n : ℕ) (d : ι → ℕ)
    (A : MvPolynomial (ι × Fin n) R) (s : Set (ι × Fin n)) (hA : A ∈ supported R s) :
    polComp R n d A ∈ supported R s := by sorry
