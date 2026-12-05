-- Prove2me | Theorems.hex_8d.hex_d9.Thm_GlobalTheory_T_integrable_adelicMatrix_rapid_decay_compact_finite
-- name    : GlobalTheory.T.integrable_adelicMatrix_rapid_decay_compact_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:13:37.274109+00:00
-- url     : https://prove2.me/theorems/8dd9e841-7bf2-549e-9537-6455e063f508
-- title:
--   T: integrable adelic Matrix rapid decay compact finite
-- statement:
--   The T construction uses the integrable adelic Matrix rapid decay compact finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableAdelicMatrixRapidDecayCompactFiniteStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableAdelicMatrixRapidDecayCompactFiniteStatement.lean#L10-L11

import Mathlib
import Definitions.hex_94.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableAdelicMatrixRapidDecayCompactFinite
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableAdelicMatrixRapidDecayCompactFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrable_adelicMatrix_rapid_decay_compact_finite : ∀ (D : D7) (a b : ℕ) (μ : Measure (Mx D a b)), μ.IsAddHaarMeasure → ∀ θ : InfFam D, IsInfFam θ → ∀ f : Mx D a b → ℂ, Continuous f → ∀ K : Set (Matrix (Fin a) (Fin b) (Af D.host.F ⊗[D.host.F] D.host.E)), IsCompact K → (∀ y : Mx D a b, y.map (finPart D) ∉ K → f y = 0) → (∀ N : ℕ, ∃ C : ℝ, ∀ y : Mx D a b, (1 + ∑ τ, ∑ i, ∑ j, ‖θ τ (infPart D (y i j))‖) ^ N * ‖f y‖ ≤ C) → Integrable f μ := by sorry
