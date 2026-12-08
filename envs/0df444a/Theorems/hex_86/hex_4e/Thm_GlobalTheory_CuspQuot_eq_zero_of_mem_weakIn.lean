-- Prove2me | Theorems.hex_86.hex_4e.Thm_GlobalTheory_CuspQuot_eq_zero_of_mem_weakIn
-- name    : GlobalTheory.CuspQuot.eq_zero_of_mem_weakIn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:22:26.639486+00:00
-- url     : https://prove2.me/theorems/864e2d48-c74d-5446-90ce-6d91384c110a
-- title:
--   Cusp Quot: eq zero of mem weak In
-- statement:
--   The Cusp Quot construction uses the eq zero of mem weak In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemWeakIn.lean#L242-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemWeakIn.lean#L242-L262

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure]
variable {μ} [μ.IsMulRightInvariant] {S : Submodule ℂ (L2 (latticeGL E a) μ)}
variable [IsFiniteMeasure (GlobalTheory.AutomorphicL2Unitary.quotMeasure (latticeGL E a) μ)]
omit [μ.IsMulRightInvariant] [IsFiniteMeasure (GlobalTheory.AutomorphicL2Unitary.quotMeasure (latticeGL E a) μ)]

theorem GlobalTheory.CuspQuot.eq_zero_of_mem_weakIn {φ : Sm E a} (hφ : Continuous φ.1) {C : ℝ} (hC : ∀ g, ‖φ.1 g‖ ≤ C)
    (h : φ ∈ weakIn μ S) (h' : φ ∈ weakIn μ Sᗮ) : φ = 0 := by sorry
