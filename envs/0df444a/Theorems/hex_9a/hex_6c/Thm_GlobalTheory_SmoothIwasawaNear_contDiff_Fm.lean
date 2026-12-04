-- Prove2me | Theorems.hex_9a.hex_6c.Thm_GlobalTheory_SmoothIwasawaNear_contDiff_Fm
-- name    : GlobalTheory.SmoothIwasawaNear.contDiff_Fm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:40:49.407526+00:00
-- url     : https://prove2.me/theorems/9a6cac8a-58fb-5d56-b0d9-b70f487bfab1
-- title:
--   Smooth Iwasawa Near: cont Diff Fm
-- statement:
--   The Smooth Iwasawa Near construction uses the cont Diff Fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IwasawaDecompositionSmoothNearOne.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IwasawaDecompositionSmoothNearOne.lean#L49-L50

import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwasawaDecompositionSmoothNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped Matrix.Norms.Operator
noncomputable section
open GlobalTheory GlobalTheory.SmoothIwasawaNear
variable (E : Type) [Field E] [NumberField E] {c N : ℕ} {n : Fin c → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N)

theorem GlobalTheory.SmoothIwasawaNear.contDiff_Fm {k : WithTop ℕ∞} : ContDiff ℝ k (Fm E e) := by sorry
