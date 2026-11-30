-- Prove2me | Theorems.hex_73.hex_a3.Thm_Formalism_MainNotions_G_PolBridge_isoSub_eq_bot
-- name    : Formalism.MainNotions.G.PolBridge.isoSub_eq_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:26:49.409056+00:00
-- url     : https://prove2.me/theorems/73a3f201-70c7-5e32-9d83-2badd3a89a3d
-- title:
--   Pol Bridge: iso Sub eq bot
-- statement:
--   The Pol Bridge construction uses the iso Sub eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L145-L149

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

theorem Formalism.MainNotions.G.PolBridge.isoSub_eq_bot (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (Lt : Letters (Fin N)) (S : Set (Fin N))
    (mu : Fin r → ℤ) (hmu : ¬ Dominant mu) : isoSub (glOps K r Lt S) mu = ⊥ := by sorry
