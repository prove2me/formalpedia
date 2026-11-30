-- Prove2me | Theorems.hex_b0.hex_6c.Thm_Formalism_MainNotions_G_PolBridge_polGen_le_ycond
-- name    : Formalism.MainNotions.G.PolBridge.polGen_le_ycond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:47:50.031259+00:00
-- url     : https://prove2.me/theorems/b06c6d77-a542-5b18-ba98-926a729db48b
-- title:
--   Pol Bridge: pol Gen le ycond
-- statement:
--   The Pol Bridge construction uses the pol Gen le ycond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L82-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L82-L93

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.PolBridge.polGen_le_ycond (LL : ChainLetters N) (j : ℕ) (M : WithTop ℤ) (G : MvPolynomial (Fin N × Fin r) K)
    (hG : G ∈ YCond K (r := r) LL j M) :
    polGenSub K (⟨LL.vec⟩ : Letters (Fin N)) {i : Fin N | (i : ℕ) < j} G ≤ YCond K (r := r) LL j M := by sorry
