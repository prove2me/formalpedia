-- Prove2me | Theorems.hex_a7.hex_93.Thm_UpperTheory_V_Cj_A_partA_of
-- name    : UpperTheory.V.Cj.A.partA_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:51:05.209195+00:00
-- url     : https://prove2.me/theorems/a79306f9-1048-5b28-b566-00fe27735d0a
-- title:
--   A: part A of
-- statement:
--   The A construction uses the part A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartitionSolutions/AbsTransOf.lean#L64-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartitionSolutions/AbsTransOf.lean#L64-L89

import Definitions.hex_99.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_SplitFacts
import Definitions.hex_71.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
import Definitions.hex_b1.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRhamInj
import Definitions.hex_6c.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_AltAddRadial
import Definitions.hex_c0.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_AbsTransOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Geo
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.A

theorem UpperTheory.V.Cj.A.partA_of (h1 : AbsTrans) (h2 : SuppFwd) (h3 : SuppBwd) (h4 : LevCorr) : PartA := by sorry
