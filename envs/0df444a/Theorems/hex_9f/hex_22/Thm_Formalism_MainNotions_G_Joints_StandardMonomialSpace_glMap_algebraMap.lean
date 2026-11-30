-- Prove2me | Theorems.hex_9f.hex_22.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_glMap_algebraMap
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.glMap_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:51:47.988471+00:00
-- url     : https://prove2.me/theorems/9f229fd2-5e79-4edf-9fd7-6df5cf4d2ae4
-- title:
--   Standard Monomial Space: gl Map algebra Map
-- statement:
--   The Standard Monomial Space construction uses the gl Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L36-L39

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.glMap_algebraMap (f : R →+* R') (n : ℕ) (x : MvPolynomial (Fin n × Fin n) R) :
    glMap f n (algebraMap _ (GLCoord R n) x) = algebraMap _ (GLCoord R' n) (MvPolynomial.map f x) := by sorry
