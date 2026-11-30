-- Prove2me | Theorems.hex_6d.hex_77.Thm_P2M_GlobalTheory_CentConj_sh_sh__b6bab115692d
-- name    : P2M_GlobalTheory_CentConj_sh_sh__b6bab115692d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:43.736331+00:00
-- url     : https://prove2.me/theorems/6d77223f-8a4a-5708-b595-02b6fb8392df
-- title:
--   P2 M Global Theory Cent Conj sh sh  b6bab115692d: P2 M Global Theory Cent Conj sh sh  b6bab115692d
-- statement:
--   The P2 M Global Theory Cent Conj sh sh  b6bab115692d construction uses the P2 M Global Theory Cent Conj sh sh  b6bab115692d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserInvolution.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserInvolution.lean#L21-L21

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

theorem P2M_GlobalTheory_CentConj_sh_sh__b6bab115692d (G : HTGroup p) (x : G.C) : sh G (sh G x) = x := by sorry

alias «GlobalTheory».«CentConj».«sh_sh'» := P2M_GlobalTheory_CentConj_sh_sh__b6bab115692d
