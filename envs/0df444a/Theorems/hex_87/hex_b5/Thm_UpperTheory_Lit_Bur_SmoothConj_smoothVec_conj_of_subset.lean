-- Prove2me | Theorems.hex_87.hex_b5.Thm_UpperTheory_Lit_Bur_SmoothConj_smoothVec_conj_of_subset
-- name    : UpperTheory.Lit.Bur.SmoothConj.smoothVec_conj_of_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:41:43.868539+00:00
-- url     : https://prove2.me/theorems/87b5102f-44fc-53e1-a5bc-cfb9ee29d8fe
-- title:
--   Smooth Conj: smooth Vec conj of subset
-- statement:
--   The Smooth Conj construction uses the smooth Vec conj of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SmoothVecConjugateUnitaryGroupIff.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SmoothVecConjugateUnitaryGroupIff.lean#L59-L73

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_13.hex_b0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SmoothVecConjugateUnitaryGroupIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open scoped ContDiff
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.SmoothConj
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem UpperTheory.Lit.Bur.SmoothConj.smoothVec_conj_of_subset {L L' : Set (Matrix (Fin n) (Fin n) ℂ)}
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {Q Qi : Matrix (Fin n) (Fin n) ℂ}
    (h1 : Q * Qi = 1) (h2 : Qi * Q = 1) (hL : ∀ X ∈ L', Q * X * Qi ∈ L) {v : H}
    (hv : SmoothVec L σ v) : SmoothVec L' (fun g => σ (Q * g * Qi)) v := by sorry
