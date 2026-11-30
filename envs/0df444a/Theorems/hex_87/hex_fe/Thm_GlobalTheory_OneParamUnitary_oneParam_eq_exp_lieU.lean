-- Prove2me | Theorems.hex_87.hex_fe.Thm_GlobalTheory_OneParamUnitary_oneParam_eq_exp_lieU
-- name    : GlobalTheory.OneParamUnitary.oneParam_eq_exp_lieU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:59.150217+00:00
-- url     : https://prove2.me/theorems/87fea00a-9814-514d-b08d-30bc518d7cd8
-- title:
--   One Param Unitary: one Param eq exp lie U
-- statement:
--   The One Param Unitary construction uses the one Param eq exp lie U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParamUnitaryMatrixEqExpLieAlgebra.lean#L13-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParamUnitaryMatrixEqExpLieAlgebra.lean#L13-L67

import Mathlib
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_24.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamUnitaryMatrixEqExpLieAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.OneParamUnitary
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.OneParamUnitary.oneParam_eq_exp_lieU {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (u : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hc : Continuous u) (h0 : u 0 = 1) (hadd : ∀ s t, u (s + t) = u s * u t)
    (hU : ∀ t, u t ∈ Formalism.QuantumDeterminants.UH G) :
    ∃ Y ∈ GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.lieU G, ∀ t : ℝ, u t = NormedSpace.exp (t • Y) := by sorry
