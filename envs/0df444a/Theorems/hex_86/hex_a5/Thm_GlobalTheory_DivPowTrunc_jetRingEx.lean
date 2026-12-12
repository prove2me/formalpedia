-- Prove2me | Theorems.hex_86.hex_a5.Thm_GlobalTheory_DivPowTrunc_jetRingEx
-- name    : GlobalTheory.DivPowTrunc.jetRingEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:16:43.670206+00:00
-- url     : https://prove2.me/theorems/86a590db-58cf-5dc7-8442-a4a8839e599c
-- title:
--   Div Pow Trunc: jet Ring Ex
-- statement:
--   The Div Pow Trunc construction uses the jet Ring Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DpowMemPow.lean#L414-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DpowMemPow.lean#L414-L415

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_43.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpowMemPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.Cris GlobalTheory.LatJet
open scoped Classical

theorem GlobalTheory.DivPowTrunc.jetRingEx : GlobalTheory.LatJet.JetRingEx := by sorry
