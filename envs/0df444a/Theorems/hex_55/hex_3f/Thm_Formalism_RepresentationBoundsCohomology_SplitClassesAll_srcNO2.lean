-- Prove2me | Theorems.hex_55.hex_3f.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_srcNO2
-- name    : Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNO2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:18:13.489066+00:00
-- url     : https://prove2.me/theorems/553f9f78-11a0-525b-958c-6c7e7f8f6122
-- title:
--   Split Classes All: src NO2
-- statement:
--   The Split Classes All construction uses the src NO2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/SourceCaseBSpecialHolds.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/SourceCaseBSpecialHolds.lean#L86-L89

import Definitions.hex_29.hex_33.Def_Formalism_WachLatticeTwists_SplitClassesAll_SourceTwoCasesOrSubfield
import Definitions.hex_7c.hex_69.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SrcNO
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
import Definitions.hex_af.hex_c9.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SourceCaseBSpecialHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JN

theorem Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNO2 : StatSrcNO2 := by sorry
