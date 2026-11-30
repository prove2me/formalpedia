-- Prove2me | Theorems.hex_d7.hex_23.Thm_GlobalTheory_T_fockHarmonic_mem_finiteDimensional_compactStable
-- name    : GlobalTheory.T.fockHarmonic_mem_finiteDimensional_compactStable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:33:56.687235+00:00
-- url     : https://prove2.me/theorems/d723e6fc-00c5-5049-ac20-d26f0aa41e5f
-- title:
--   T: fock Harmonic mem finite Dimensional compact Stable
-- statement:
--   The T construction uses the fock Harmonic mem finite Dimensional compact Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStable
import Mathlib
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_cd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fockHarmonic_mem_finiteDimensional_compactStable : ∀ (P Q R S : ℕ) (h : Pol P Q R S), h ∈ harm2 P Q R S → ∃ H0 : Submodule ℂ (Pol P Q R S), FiniteDimensional ℂ H0 ∧ h ∈ H0 ∧ (∀ v ∈ H0, v ∈ harm2 P Q R S) ∧ KStable (fockAct1 P Q R S) H0 ∧ KStable (fockAct2 P Q R S) H0 := by sorry
