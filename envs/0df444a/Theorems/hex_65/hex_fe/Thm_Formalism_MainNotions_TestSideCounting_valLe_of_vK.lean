-- Prove2me | Theorems.hex_65.hex_fe.Thm_Formalism_MainNotions_TestSideCounting_valLe_of_vK
-- name    : Formalism.MainNotions.TestSideCounting.valLe_of_vK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:49:10.763792+00:00
-- url     : https://prove2.me/theorems/65fe9db6-ec78-5128-8b87-65fb0678f4af
-- title:
--   Test Side Counting: val Le of v K
-- statement:
--   The Test Side Counting construction uses the val Le of v K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ValLeOfVK.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ValLeOfVK.lean#L14-L42

import Definitions.hex_8b.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_XiStepNOfP
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.Pf14 Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.TestSideCounting.valLe_of_vK {p : ℕ} (S : UniformizedDVR p O) (D : ℕ) (a : O)
    (h : Formalism.MainNotions.PlaneGramData.leQ (vK p (algebraMap O (KK O) a)) (D : ℝ)) :
    ValLe (Kf := KK O) (p : O) D (algebraMap O (KK O) a) := by sorry
