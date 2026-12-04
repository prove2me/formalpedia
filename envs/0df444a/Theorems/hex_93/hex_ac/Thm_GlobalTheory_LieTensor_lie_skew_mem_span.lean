-- Prove2me | Theorems.hex_93.hex_ac.Thm_GlobalTheory_LieTensor_lie_skew_mem_span
-- name    : GlobalTheory.LieTensor.lie_skew_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:44.653236+00:00
-- url     : https://prove2.me/theorems/93ac6942-a0e2-5fe0-8597-6bf15cc5ce2f
-- title:
--   Lie Tensor: lie skew mem span
-- statement:
--   The Lie Tensor construction uses the lie skew mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieDerivativeInducedTensorForms.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieDerivativeInducedTensorForms.lean#L29-L48

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.LieTensor
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.LieTensor.lie_skew_mem_span {N : ℕ} (ψ : Sm E N)
    (hψ : ψ ∈ finVec (cptRep E N)) (S : Matrix (Fin N) (Fin N) (Cinf E)) (hS : S.conjTranspose = -S) :
    lie E N (toL S) ψ ∈ Submodule.span ℂ (Set.range fun k => cptRep E N k ψ) := by sorry
