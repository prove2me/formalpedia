-- Prove2me | Theorems.hex_c9.hex_00.Thm_GlobalTheory_T_level_stepZero_at_twistPrime_full
-- name    : GlobalTheory.T.level_stepZero_at_twistPrime_full
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:55.540162+00:00
-- url     : https://prove2.me/theorems/c900475e-cba1-575b-8c70-2a775ebcbdf0
-- title:
--   T: level step Zero at twist Prime full
-- statement:
--   The T construction uses the level step Zero at twist Prime full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelStepZeroAtTwistPrimeFullStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelStepZeroAtTwistPrimeFullStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ab.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFull
import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_stepZero_at_twistPrime_full : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs → cst.Ok → GrpQ (R := R) sel mu cst 0 P 1 ⟨⊤, 1⟩ ∧ ChrQ Ch sel mu cst 0 P 1 ⟨⊤, 1⟩ := by sorry
