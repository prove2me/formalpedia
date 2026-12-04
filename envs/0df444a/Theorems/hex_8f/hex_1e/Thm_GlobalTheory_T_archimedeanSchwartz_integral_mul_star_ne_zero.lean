-- Prove2me | Theorems.hex_8f.hex_1e.Thm_GlobalTheory_T_archimedeanSchwartz_integral_mul_star_ne_zero
-- name    : GlobalTheory.T.archimedeanSchwartz_integral_mul_star_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:46:35.8645+00:00
-- url     : https://prove2.me/theorems/8f1e3c55-3424-5d01-841e-76d01c7eda92
-- title:
--   T: archimedean Schwartz integral mul star ne zero
-- statement:
--   The T construction uses the archimedean Schwartz integral mul star ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSchwartzIntegralMulStarNeZeroStatement.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSchwartzIntegralMulStarNeZeroStatement.lean#L12-L14

import Mathlib
import Definitions.hex_0f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSchwartzIntegralMulStarNeZero
import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_8f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSchwartzIntegralMulStarNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.archimedeanSchwartz_integral_mul_star_ne_zero : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (f : SInf F κ), f ≠ 0 →
    (∫ x : κ → mixedEmbedding.mixedSpace F, f x * star (f x)) ≠ 0 := by sorry
