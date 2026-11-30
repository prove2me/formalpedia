-- Prove2me | Theorems.hex_8b.hex_dd.Thm_Formalism_MainNotions_G_Joints_Sc_le
-- name    : Formalism.MainNotions.G.Joints.Sc_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:28.894061+00:00
-- url     : https://prove2.me/theorems/8bdd579b-f794-5798-8403-fa94648b8303
-- title:
--   Joints: Sc le
-- statement:
--   The Joints construction uses the Sc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L185-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L185-L214

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_ee.hex_fb.Thm_P2M_Formalism_BasicNotions_ParameterChoice__Sc_le_dd78745ba45d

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

theorem Formalism.MainNotions.G.Joints.Sc_le {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) : L.Sc ≤ L.sc.b' / L.sc.x := by sorry
