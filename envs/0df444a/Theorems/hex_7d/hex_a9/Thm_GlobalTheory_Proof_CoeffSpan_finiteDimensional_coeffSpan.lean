-- Prove2me | Theorems.hex_7d.hex_a9.Thm_GlobalTheory_Proof_CoeffSpan_finiteDimensional_coeffSpan
-- name    : GlobalTheory.Proof.CoeffSpan.finiteDimensional_coeffSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:19:15.672128+00:00
-- url     : https://prove2.me/theorems/7da94445-c74a-569b-8366-f4409f6c413a
-- title:
--   Coeff Span: finite Dimensional coeff Span
-- statement:
--   The Coeff Span construction uses the finite Dimensional coeff Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalMatrixCoefficientSpan.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalMatrixCoefficientSpan.lean#L6-L17

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_1d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalMatrixCoefficientSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.CoeffSpan

theorem GlobalTheory.Proof.CoeffSpan.finiteDimensional_coeffSpan (K W : Type) [Group K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ K W) : FiniteDimensional ℂ (GlobalTheory.Published.AutFin.coeffSpan ρ) := by sorry
