-- Prove2me | Theorems.hex_68.hex_8a.Thm_Formalism_L2_SG_GramJoint_dNeZeroAt_of
-- name    : Formalism.L2.SG.GramJoint.dNeZeroAt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:01:39.1341+00:00
-- url     : https://prove2.me/theorems/688abdd1-8879-4be5-8140-99fcaf27cdf9
-- title:
--   Gram Joint: d Ne Zero At of
-- statement:
--   The Gram Joint construction uses the d Ne Zero At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/GramJoint.lean#L183-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/GramJoint.lean#L183-L206

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GramJoint
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S

theorem Formalism.L2.SG.GramJoint.dNeZeroAt_of (h : GNonnegAt) : DNeZeroAt := by sorry
