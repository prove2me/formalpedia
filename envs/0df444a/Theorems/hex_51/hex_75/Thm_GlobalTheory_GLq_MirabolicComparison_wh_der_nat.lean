-- Prove2me | Theorems.hex_51.hex_75.Thm_GlobalTheory_GLq_MirabolicComparison_wh_der_nat
-- name    : GlobalTheory.GLq.MirabolicComparison.wh_der_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:28.700088+00:00
-- url     : https://prove2.me/theorems/517503d9-3ddb-5878-9dd0-6d129e7b71e8
-- title:
--   Mirabolic Comparison: wh der nat
-- statement:
--   The Mirabolic Comparison construction uses the wh der nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MirabolicTraceGeWhittakerDimensionGLn.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MirabolicTraceGeWhittakerDimensionGLn.lean#L64-L77

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTracePatternIdempotentExchangeStatement
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSumStatement
import Definitions.hex_f9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeFieldStatement
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecompStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_0d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicTraceGeWhittakerDimensionGLn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.MirabolicComparison

theorem GlobalTheory.GLq.MirabolicComparison.wh_der_nat (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (N i : ℕ) (hi : i ≤ N)
    (χ : Gn g N → ℂ) (hχ : IsChar χ) : ∃ n : ℕ, wh ψ (der ψ i χ) = n := by sorry
