-- Prove2me | Theorems.hex_af.hex_92.Thm_Formalism_MainNotions_G_GLWeightTheory_genericMatrixInverse_eq_adjugate
-- name    : Formalism.MainNotions.G.GLWeightTheory.genericMatrixInverse_eq_adjugate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:09:47.299294+00:00
-- url     : https://prove2.me/theorems/af925af2-14c8-5bf9-9cbc-36e0a7a373ef
-- title:
--   GLWeight Theory: generic Matrix Inverse eq adjugate
-- statement:
--   The GLWeight Theory construction uses the generic Matrix Inverse eq adjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GeneratedModuleWeightLemmaOfInterfaces.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GeneratedModuleWeightLemmaOfInterfaces.lean#L11-L15

import Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
import Definitions.hex_d6.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedModuleWeightLemmaOfInterfaces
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.genericMatrixInverse_eq_adjugate (R : Type*) [CommRing R] (n : ℕ) :
    genericMatrixInverse R n = (IsLocalization.Away.invSelf (S := GLCoord R n) (genMat R n).det) •
      ((genMat R n).adjugate.map (algebraMap _ (GLCoord R n))) := by sorry
