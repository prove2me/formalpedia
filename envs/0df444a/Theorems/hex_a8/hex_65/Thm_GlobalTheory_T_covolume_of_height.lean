-- Prove2me | Theorems.hex_a8.hex_65.Thm_GlobalTheory_T_covolume_of_height
-- name    : GlobalTheory.T.covolume_of_height
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T09:09:22.82014+00:00
-- url     : https://prove2.me/theorems/a8653b41-8055-5538-849c-ea5541c6a354
-- title:
--   T: covolume of height
-- statement:
--   The T construction uses the covolume of height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeOfHeightPrintsStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeOfHeightPrintsStatement.lean#L16-L17

import Mathlib
import Definitions.hex_2e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeOfHeightHyp
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_57.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsThetaMeanSquareNorm_a4389dd56d14ec00
import Definitions.hex_a8.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesY
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ed.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefProd
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_aa.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeOfHeightPrintsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop

theorem GlobalTheory.T.covolume_of_height : Slim → HypothesesXH → (∃ r, GlobalTheory.CovTest.Ch2Const r) → CovolX := by sorry
