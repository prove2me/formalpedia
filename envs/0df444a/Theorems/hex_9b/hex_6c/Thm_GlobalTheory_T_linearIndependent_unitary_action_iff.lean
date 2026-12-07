-- Prove2me | Theorems.hex_9b.hex_6c.Thm_GlobalTheory_T_linearIndependent_unitary_action_iff
-- name    : GlobalTheory.T.linearIndependent_unitary_action_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:21:06.805618+00:00
-- url     : https://prove2.me/theorems/9b6c79b1-9031-5c6e-a4a2-49b8d56df6eb
-- title:
--   T: linear Independent unitary action iff
-- statement:
--   The T construction uses the linear Independent unitary action iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentUnitaryActionIffStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentUnitaryActionIffStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5a.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentUnitaryActionIff
import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureData
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_ee.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentUnitaryActionIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearIndependent_unitary_action_iff : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) (M n : ℕ) (J : Matrix (Fin M) (Fin M) E) (h : HA R σ J) (X : Fin n → Fin M → R ⊗[F] E), LinearIndependent (R ⊗[F] E) (actW R σ J h X) ↔ LinearIndependent (R ⊗[F] E) X := by sorry
