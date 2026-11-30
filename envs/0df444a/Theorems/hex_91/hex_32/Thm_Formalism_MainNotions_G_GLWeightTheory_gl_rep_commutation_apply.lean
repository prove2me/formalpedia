-- Prove2me | Theorems.hex_91.hex_32.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_rep_commutation_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.gl_rep_commutation_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:25:23.809276+00:00
-- url     : https://prove2.me/theorems/91323374-a253-54c1-a28a-8782b998ec88
-- title:
--   GLWeight Theory: gl rep commutation apply
-- statement:
--   The GLWeight Theory construction uses the gl rep commutation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IrreducibleStableContainsEqTop.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IrreducibleStableContainsEqTop.lean#L16-L25

import Definitions.hex_d1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightLatticeOfFirstPart
import Definitions.hex_69.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IrreducibleStableContainsEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.gl_rep_commutation_apply {E : GLOps n (KK O) V} (hE : IsGLRep E) (a b c d : Fin n) (x : V) :
    E a b (E c d x) = E c d (E a b x) + (if b = c then E a d x else 0) - (if d = a then E c b x else 0) := by sorry
