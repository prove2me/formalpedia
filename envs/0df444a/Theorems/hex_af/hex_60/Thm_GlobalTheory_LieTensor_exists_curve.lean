-- Prove2me | Theorems.hex_af.hex_60.Thm_GlobalTheory_LieTensor_exists_curve
-- name    : GlobalTheory.LieTensor.exists_curve
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:16:01.536929+00:00
-- url     : https://prove2.me/theorems/af60785b-57a1-56cd-be4e-6e54e6f1a773
-- title:
--   Lie Tensor: exists curve
-- statement:
--   The Lie Tensor construction uses the exists curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieDerivativeInducedTensorForms.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieDerivativeInducedTensorForms.lean#L17-L27

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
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
omit [IsTotallyComplex E]

theorem GlobalTheory.LieTensor.exists_curve {a : ℕ} (Z : Matrix (Fin a) (Fin a) (Cinf E)) :
    ∃ c : ℝ → GL (Fin a) (Cinf E), c 0 = 1 ∧ HasDerivAt (fun t => toL (c t).val) (toL Z) 0 ∧
      (Z.conjTranspose = -Z → ∀ t, (c t).val ∈ Matrix.unitaryGroup (Fin a) (Cinf E)) := by sorry
