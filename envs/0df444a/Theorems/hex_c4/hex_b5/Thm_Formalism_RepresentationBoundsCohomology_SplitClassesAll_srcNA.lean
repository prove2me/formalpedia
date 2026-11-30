-- Prove2me | Theorems.hex_c4.hex_b5.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_srcNA
-- name    : Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:19.328804+00:00
-- url     : https://prove2.me/theorems/c4b57339-6c9c-5545-aea3-12dba4fcc277
-- title:
--   Split Classes All: src NA
-- statement:
--   The Split Classes All construction uses the src NA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/SourceCaseBSpecialHolds.lean#L12-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/SourceCaseBSpecialHolds.lean#L12-L76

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
set_option maxHeartbeats 4000000

theorem Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNA : StatSrcNA := by sorry
