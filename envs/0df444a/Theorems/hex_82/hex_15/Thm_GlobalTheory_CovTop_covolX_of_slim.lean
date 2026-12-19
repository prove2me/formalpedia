-- Prove2me | Theorems.hex_82.hex_15.Thm_GlobalTheory_CovTop_covolX_of_slim
-- name    : GlobalTheory.CovTop.covolX_of_slim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T09:05:27.757485+00:00
-- url     : https://prove2.me/theorems/8215d104-e970-5b69-8c8c-cff65793bcc3
-- title:
--   Cov Top: covol X of slim
-- statement:
--   The Cov Top construction uses the covol X of slim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeOfHeightHyp.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeOfHeightHyp.lean#L22-L27

import Mathlib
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
import Definitions.hex_4e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondJetsMoretBaillyStatement
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotingOfPublishedInputsStatement
import Definitions.hex_59.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeFromHeightTheoremsStatement
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hypotheses3OfSlim
import Definitions.hex_2e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeOfHeightHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop

theorem GlobalTheory.CovTop.covolX_of_slim : Slim → HypothesesXH → (∃ r, GlobalTheory.CovTest.Ch2Const r) → CovolX := by sorry
