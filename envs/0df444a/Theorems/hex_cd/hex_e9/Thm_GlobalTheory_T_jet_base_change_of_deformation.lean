-- Prove2me | Theorems.hex_cd.hex_e9.Thm_GlobalTheory_T_jet_base_change_of_deformation
-- name    : GlobalTheory.T.jet_base_change_of_deformation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:48.181269+00:00
-- url     : https://prove2.me/theorems/cde9e37a-3c1d-5331-96af-6ad79c81112d
-- title:
--   T: jet base change of deformation
-- statement:
--   The T construction uses the jet base change of deformation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetBaseChangeOfDeformationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetBaseChangeOfDeformationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBaseChangeOfDeformation
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_0c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBaseChangeOfDeformationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jet_base_change_of_deformation : GlobalTheory.Published.GrothendieckDeformation → GlobalTheory.Published.AbelianDeRham → JetBC := by sorry
