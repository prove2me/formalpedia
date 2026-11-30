-- Prove2me | Theorems.hex_a9.hex_fe.Thm_Formalism_MainNotions_G_Joints_rat_padicGe_cast
-- name    : Formalism.MainNotions.G.Joints.rat_padicGe_cast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:15:27.939767+00:00
-- url     : https://prove2.me/theorems/a9fe3124-908b-47ad-9992-329938a4df0c
-- title:
--   Joints: rat padic Ge cast
-- statement:
--   The Joints construction uses the rat padic Ge cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L138-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L138-L178

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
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
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.rat_padicGe_cast {p : ℕ} (hp : p.Prime) (S : UniformizedDVR p O) [CharZero O] (x : ℚ) (c : ℕ)
    (h : Formalism.MainNotions.CovariantDegrees.PadicGe p x c) :
    ∃ o : O, ((x : ℚ) : KK O) = (p : KK O) ^ c * algebraMap O (KK O) o := by sorry
