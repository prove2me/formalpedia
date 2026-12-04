-- Prove2me | Theorems.hex_bf.hex_8d.Thm_GlobalTheory_EtaleBasis_change_basis
-- name    : GlobalTheory.EtaleBasis.change_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:19:23.204908+00:00
-- url     : https://prove2.me/theorems/bf8dab5d-7375-5c39-8b7e-56d37422a1c7
-- title:
--   Etale Basis: change basis
-- statement:
--   The Etale Basis construction uses the change basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L43-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L43-L63

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_d3.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLatticStatement
import Definitions.hex_d8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtalePhiMatrixDecompletionToWachStatement
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRangeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.EtaleBasis
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

theorem GlobalTheory.EtaleBasis.change_basis (e : Module.Basis (Fin r) R M) (σ : R →+* R) (Φ : M →+ M)
    (hΦ : ∀ c x, Φ (c • x) = σ c • Φ x) (V F₁ : Matrix (Fin r) (Fin r) R) (hV : IsUnit V)
    (h : (Matrix.of fun i j => e.repr (Φ (e j)) i : Matrix (Fin r) (Fin r) R) * V.map σ = V * F₁) :
    ∃ e' : Module.Basis (Fin r) R M, (∀ j, e' j = ∑ i, V i j • e i) ∧
      ∀ i j, e'.repr (Φ (e' j)) i = F₁ i j := by sorry
