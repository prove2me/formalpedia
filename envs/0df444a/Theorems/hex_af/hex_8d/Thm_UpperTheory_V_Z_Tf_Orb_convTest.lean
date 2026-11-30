-- Prove2me | Theorems.hex_af.hex_8d.Thm_UpperTheory_V_Z_Tf_Orb_convTest
-- name    : UpperTheory.V.Z.Tf.Orb.convTest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:22:25.049759+00:00
-- url     : https://prove2.me/theorems/af8da148-e20a-574c-b5a1-572acaba956f
-- title:
--   Orb: conv Test
-- statement:
--   The Orb construction uses the conv Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/OrbitalIntegrals/TwistedOrbitalIntegrals/ConvTest.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/OrbitalIntegrals/TwistedOrbitalIntegrals/ConvTest.lean#L5-L19

import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubini
import Definitions.hex_4c.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_ConvTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology PositivityTheory.Rg.Tf.Loc UpperTheory.V.Z.Tf.Orb

theorem UpperTheory.V.Z.Tf.Orb.convTest :
    UpperTheory.V.Z.Tf.Orb.ConvTest := by sorry
