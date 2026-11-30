-- Prove2me | Theorems.hex_a4.hex_1b.Thm_GlobalTheory_LocArith_norm_natCast_prime
-- name    : GlobalTheory.LocArith.norm_natCast_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:25.453332+00:00
-- url     : https://prove2.me/theorems/a41b8745-5a82-5ce7-99ba-1908bca50ad0
-- title:
--   Loc Arith: norm nat Cast prime
-- statement:
--   The Loc Arith construction uses the norm nat Cast prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L17-L18

import Mathlib
import Definitions.hex_35.hex_72.Def_Formalism_LocalToGlobal_LocalInduction_BridgeInd
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LocArith
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LocArith.norm_natCast_prime : ‖((l : ℕ) : Om l)‖ = (l : ℝ)⁻¹ := by sorry
