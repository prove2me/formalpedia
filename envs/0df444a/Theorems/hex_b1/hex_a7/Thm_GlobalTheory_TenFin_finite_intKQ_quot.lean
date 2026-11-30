-- Prove2me | Theorems.hex_b1.hex_a7.Thm_GlobalTheory_TenFin_finite_intKQ_quot
-- name    : GlobalTheory.TenFin.finite_intKQ_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:00:18.730131+00:00
-- url     : https://prove2.me/theorems/b1a79032-dcd7-40de-91ca-b99a62563807
-- title:
--   Ten Fin: finite int KQ quot
-- statement:
--   The Ten Fin construction uses the finite int KQ quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePadicTensorUnramifiedIntegersQuotPrimePow.lean#L52-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePadicTensorUnramifiedIntegersQuotPrimePow.lean#L52-L80

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_86.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicTensorUnramifiedIntegersQuotPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TenFin

theorem GlobalTheory.TenFin.finite_intKQ_quot : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r m : ℕ),
    Finite (GlobalTheory.LKLoc.intK p K ⧸ Ideal.span {(p : GlobalTheory.LKLoc.intK p K) ^ m}) →
    Finite (GlobalTheory.LKLoc.intK p (Qr p r) ⧸ Ideal.span {(p : GlobalTheory.LKLoc.intK p (Qr p r)) ^ m}) →
    Finite (intKQ p K r ⧸ Ideal.span {(p : intKQ p K r) ^ m}) := by sorry
