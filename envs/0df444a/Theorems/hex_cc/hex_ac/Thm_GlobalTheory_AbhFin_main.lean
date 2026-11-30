-- Prove2me | Theorems.hex_cc.hex_ac.Thm_GlobalTheory_AbhFin_main
-- name    : GlobalTheory.AbhFin.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:38.063746+00:00
-- url     : https://prove2.me/theorems/ccac6361-b328-5092-8736-598e6de3e11d
-- title:
--   Abh Fin: main
-- statement:
--   The Abh Fin construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteIntegralClosureOfFormallyUnramified.lean#L39-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteIntegralClosureOfFormallyUnramified.lean#L39-L107

import Mathlib
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinRootXPowSubC
import Definitions.hex_a3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIntegralClosureOfFormallyUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.AbhFin

theorem GlobalTheory.AbhFin.main : ∀ (R K L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [PerfectField (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : R) (e : ℕ), Irreducible π → IsUnit (e : R) → ∀ [IsDomain (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R))] [IsDiscreteValuationRing (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R))], Module.Finite (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R)) (integralClosure (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R)) (TensorProduct R (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R)) L)) := by sorry
