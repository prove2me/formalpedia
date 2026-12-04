-- Prove2me | Theorems.hex_96.hex_28.Thm_Formalism_MainNotions_TestSideCounting_restTSX
-- name    : Formalism.MainNotions.TestSideCounting.restTSX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:07.457601+00:00
-- url     : https://prove2.me/theorems/96289964-9280-505e-a3f5-0c2bab71c6cc
-- title:
--   Test Side Counting: rest TSX
-- statement:
--   The Test Side Counting construction uses the rest TSX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/JetMatrixAlgebra.lean#L329-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/JetMatrixAlgebra.lean#L329-L329

import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
import Definitions.hex_8c.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FormCoreSKXOf
import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideCounting.restTSX : RestTSX := by sorry
