-- Prove2me | Theorems.hex_c5.hex_32.Thm_GlobalTheory_HWL_BanachModel_log_tendsto
-- name    : GlobalTheory.HWL.BanachModel.log_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:08:21.742275+00:00
-- url     : https://prove2.me/theorems/c5321ea1-bce2-5052-ab3d-6e7580d40d62
-- title:
--   Banach Model: log tendsto
-- statement:
--   The Banach Model construction uses the log tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBanachModelTensorAcris.lean#L107-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBanachModelTensorAcris.lean#L107-L141

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGaloisStatement
import Definitions.hex_95.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcris
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachModel
variable {p : ℕ} {A N : Type} [CommRing A] [NormedCommRing N] [Algebra A N]

theorem GlobalTheory.HWL.BanachModel.log_tendsto (hp : 2 ≤ p)
    (hn : ∀ (x : N) (r : ℕ), ‖x‖ ≤ ((p : ℝ)⁻¹) ^ r ↔ ∃ y : A, x = (p : N) ^ r * algebraMap A N y)
    {L : Type} [Field L] [CharZero L] (c : L →+* N) (μ t : A)
    (h : ∀ r : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∃ u z : A, ((n.factorial : ℕ) : A) * u =
      ∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : A) * μ ^ (k + 1) ∧
        t - u = (p : A) ^ r * z) :
    Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      c ((-1 : L) ^ (k + 1) / (k : L)) * algebraMap A N μ ^ k) Filter.atTop (nhds (algebraMap A N t)) := by sorry
