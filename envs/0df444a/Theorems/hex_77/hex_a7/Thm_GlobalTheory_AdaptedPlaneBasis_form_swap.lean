-- Prove2me | Theorems.hex_77.hex_a7.Thm_GlobalTheory_AdaptedPlaneBasis_form_swap
-- name    : GlobalTheory.AdaptedPlaneBasis.form_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:12:24.131147+00:00
-- url     : https://prove2.me/theorems/77a74544-2c45-5c1a-9699-fad940648eb8
-- title:
--   Adapted Plane Basis: form swap
-- statement:
--   The Adapted Plane Basis construction uses the form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementSplitBasis.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementSplitBasis.lean#L42-L49

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.AdaptedPlaneBasis
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdaptedPlaneBasis.form_swap {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {k : ℕ} {J : Matrix (Fin k) (Fin k) E}
    (hJ : ∀ i j, σ (J j i) = -J i j) (x y : Fin k → E) : form σ J y x = -σ (form σ J x y) := by sorry
