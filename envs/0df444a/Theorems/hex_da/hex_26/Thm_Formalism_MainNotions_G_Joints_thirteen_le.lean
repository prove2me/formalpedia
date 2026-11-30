-- Prove2me | Theorems.hex_da.hex_26.Thm_Formalism_MainNotions_G_Joints_thirteen_le
-- name    : Formalism.MainNotions.G.Joints.thirteen_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:05.994812+00:00
-- url     : https://prove2.me/theorems/da26a2a4-1952-5eba-8f2a-80cbb498be6b
-- title:
--   Joints: thirteen le
-- statement:
--   The Joints construction uses the thirteen le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L163-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L163-L183

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.thirteen_le {D : D7} (L : SizeData₂ D) (h13 : 13 ≤ ⌊L.sc.x ^ (L.sc.ez / 5)⌋₊) (p : ℕ) (hp : p.Prime)
    (hc0 : IsResidueClassZero D p) : 13 ≤ p := by sorry
