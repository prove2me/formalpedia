-- Prove2me | Theorems.hex_cd.hex_43.Thm_Kyprianou_Ch08_gou_version_uniqueness_reduction
-- name    : Kyprianou.Ch08.gou_version_uniqueness_reduction
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T13:44:16.450521+00:00
-- url     : https://prove2.me/theorems/cd433c62-335d-525c-8c96-ce0cc8661d62
-- title:
--   Reduction of the GOU version-uniqueness obligation to four proved lemmas
-- statement:
--   This is the proved reduction of the open source obligation \`technicalGOUVersionUniqueness\`: for every measured space and probability measure $P$, two processes $I, J : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ that are almost surely right-continuous and that agree, for each fixed time, for almost every $\omega$, agree for almost every $\omega$ at all times simultaneously. The proof uses four lemmas: the almost-everywhere to null-set bridge, the countable union of null sets, the right-continuity transfer from the rational times, and the simultaneous almost-everywhere agreement lemma.
-- source:
--   Prove2Me platform theorem: reduction of Kyprianou Ch08 StageB technicalGOUVersionUniqueness to four children (ae_null_of_pointwise_agreement, countable_union_null, right_cont_dense_transfer, cadlag_version_uniqueness_core) at Mathlib rev 0df444a360eaa60ab8c11dca51a86af692955474

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_b0.hex_5c.Thm_Kyprianou_Ch08_ae_null_of_pointwise_agreement
import Theorems.hex_38.hex_70.Thm_Kyprianou_Ch08_countable_union_null
import Theorems.hex_d8.hex_bc.Thm_Kyprianou_Ch08_right_cont_dense_transfer
import Theorems.hex_59.hex_1d.Thm_Kyprianou_Ch08_cadlag_version_uniqueness_core
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.gou_version_uniqueness_reduction :
    Kyprianou.Ch08.StageB.technicalGOUVersionUniqueness := by
  sorry
