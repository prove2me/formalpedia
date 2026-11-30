-- Prove2me | Theorems.hex_50.hex_7c.Thm_P2M_GlobalTheory_CentConj_sh_one__316eab6714d8
-- name    : P2M_GlobalTheory_CentConj_sh_one__316eab6714d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:42.720129+00:00
-- url     : https://prove2.me/theorems/507c9fa1-b6e6-501e-8203-72d53d8d2ab5
-- title:
--   P2 M Global Theory Cent Conj sh one  316eab6714d8: P2 M Global Theory Cent Conj sh one  316eab6714d8
-- statement:
--   The P2 M Global Theory Cent Conj sh one  316eab6714d8 construction uses the P2 M Global Theory Cent Conj sh one  316eab6714d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserInvolution.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserInvolution.lean#L18-L19

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CentConj
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_CentConj_sh_one__316eab6714d8 (G : HTGroup p) : sh G 1 = 1 := by sorry

alias «GlobalTheory».«CentConj».«sh_one'» := P2M_GlobalTheory_CentConj_sh_one__316eab6714d8
