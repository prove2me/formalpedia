-- Prove2me | Theorems.hex_96.hex_81.Thm_Formalism_RepresentationBoundsCohomology_JN_short_exact_sequence_holds
-- name    : Formalism.RepresentationBoundsCohomology.JN.short_exact_sequence_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:29.070369+00:00
-- url     : https://prove2.me/theorems/9681b0ab-37a6-5373-8574-5f53e5ba1400
-- title:
--   JN: short exact sequence holds
-- statement:
--   The JN construction uses the short exact sequence holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/ShortExactSequenceHolds.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/ShortExactSequenceHolds.lean#L105-L111

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JN.short_exact_sequence_holds : StatSES := by sorry
