-- Prove2me | Theorems.hex_58.hex_68.Thm_GlobalTheory_T_ae_fibre_points_card_eq_degree
-- name    : GlobalTheory.T.ae_fibre_points_card_eq_degree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:54:29.062884+00:00
-- url     : https://prove2.me/theorems/5868da13-4879-598a-bd98-fbc8180fe8cf
-- title:
--   T: ae fibre points card eq degree
-- statement:
--   The T construction uses the ae fibre points card eq degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AeFibrePointsCardEqDegreeStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AeFibrePointsCardEqDegreeStatement.lean#L11-L14

import Mathlib
import Definitions.hex_f6.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegree
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_bc.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCountStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Theorems.hex_5b.hex_8a.Thm_GlobalTheory_CompanionTheory_Relay_ae_fibre_points_card_eq_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ae_fibre_points_card_eq_degree : ∀ (n e δ : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
  (f : MvPolynomial (Fin (e + 1) × Fin n) ℂ), IsProjPrime W → IsChowForm W (e + 1) f → IsMultiHomog δ f →
    ∀ᵐ π : Fin (e + 1) → Fin n → ℂ, (fibrePts (coneSet h W) π).encard = δ := by sorry
