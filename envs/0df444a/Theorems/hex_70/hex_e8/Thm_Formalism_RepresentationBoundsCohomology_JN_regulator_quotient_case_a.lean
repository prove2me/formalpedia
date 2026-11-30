-- Prove2me | Theorems.hex_70.hex_e8.Thm_Formalism_RepresentationBoundsCohomology_JN_regulator_quotient_case_a
-- name    : Formalism.RepresentationBoundsCohomology.JN.regulator_quotient_case_a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:09:25.457571+00:00
-- url     : https://prove2.me/theorems/70e81fa1-10d4-5511-b0b1-6940554e18a9
-- title:
--   JN: regulator quotient case a
-- statement:
--   The JN construction uses the regulator quotient case a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/RegulatorQuotientCaseA.lean#L178-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/RegulatorQuotientCaseA.lean#L178-L201

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA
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

theorem Formalism.RepresentationBoundsCohomology.JN.regulator_quotient_case_a : StatRegLQA := by sorry
