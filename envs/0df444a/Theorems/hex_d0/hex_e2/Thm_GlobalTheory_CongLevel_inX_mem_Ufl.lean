-- Prove2me | Theorems.hex_d0.hex_e2.Thm_GlobalTheory_CongLevel_inX_mem_Ufl
-- name    : GlobalTheory.CongLevel.inX_mem_Ufl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:38.574316+00:00
-- url     : https://prove2.me/theorems/d0e2fcbe-7ac1-5a3b-a1a9-ae9ee4465b69
-- title:
--   Cong Level: in X mem Ufl
-- statement:
--   The Cong Level construction uses the in X mem Ufl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L36-L40

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {k : Type} [CommRing k] {n : ℕ} (c : ℕ)

theorem GlobalTheory.CongLevel.inX_mem_Ufl (i : ℕ) (x : Fin n → k) : Loc.inX k n c x ∈ Loc.Ufl k n c i := by sorry
