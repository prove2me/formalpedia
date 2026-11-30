-- Prove2me | Theorems.hex_bc.hex_90.Thm_Formalism_MainNotions_G_Joints_two_mul_localLength_le_maxLength
-- name    : Formalism.MainNotions.G.Joints.two_mul_localLength_le_maxLength
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:42.022137+00:00
-- url     : https://prove2.me/theorems/bc90516f-40f6-5571-8492-7d34e01e3807
-- title:
--   Joints: two mul local Length le max Length
-- statement:
--   The Joints construction uses the two mul local Length le max Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L152-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L152-L161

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

theorem Formalism.MainNotions.G.Joints.two_mul_localLength_le_maxLength {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) (hx : Real.exp 1 ≤ L.sc.x) (p : ℕ)
    (hp : p.Prime) (hc : IsResidueClassZero D p) : 2 * L1 D L.sc p ≤ L2 D L.sc := by sorry
