-- Prove2me | Theorems.hex_6f.hex_f2.Thm_GlobalTheory_CuspGeo_TraceUnitary_trBil_apply
-- name    : GlobalTheory.CuspGeo.TraceUnitary.trBil_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:34.168907+00:00
-- url     : https://prove2.me/theorems/6ff21132-233b-5b1e-93ef-deb377935fb5
-- title:
--   Trace Unitary: tr Bil apply
-- statement:
--   The Trace Unitary construction uses the tr Bil apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasi.lean#L28-L29

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_0e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TraceUnitary
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CuspGeo.TraceUnitary.trBil_apply (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) :
    trBil σ J x y = Algebra.trace ℚ E (Formalism.UG.hform σ J x y) := by sorry
