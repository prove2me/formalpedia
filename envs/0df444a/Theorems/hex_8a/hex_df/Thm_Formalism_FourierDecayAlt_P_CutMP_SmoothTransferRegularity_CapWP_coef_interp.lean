-- Prove2me | Theorems.hex_8a.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CapWP_coef_interp
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.coef_interp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:27:29.08656+00:00
-- url     : https://prove2.me/theorems/8adff193-8a3c-575d-bb20-a5f7d0b2b3a3
-- title:
--   Cap WP: coef interp
-- statement:
--   The Cap WP construction uses the coef interp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L84-L93

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Theorems.hex_3a.hex_b6.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_taylor
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
variable {k r : ℕ}
variable {t N : ℕ} (G : Equiv.Perm (Fin t) → List (GenW k r)) (Ys : Fin (N + 1) → ℝ) (lam : Fin (N + 1) → ℂ)
  (c : ℂ) (j : ℕ)

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.coef_interp (hD : FExpDeg) (hlen : ∀ σ, (G σ).length = t) (hdeg : ∀ σ, ∀ gn ∈ G σ, gn.1.natDegree ≤ 1)
    (htN : t ≤ N) (hYs : ∀ q : Polynomial ℂ, q.natDegree ≤ N → ∑ i, lam i * q.eval (Ys i : ℂ) = q.coeff (t - j))
    (σ : Equiv.Perm (Fin t)) (tm : Polynomial ℂ × List (B.Mat k r)) (htm : tm ∈ fexp (G σ)) :
    tm.1.natDegree + tm.2.length ≤ t ∧
      ∑ i, lam i * tm.1.eval ((Ys i : ℂ) + c) = (Polynomial.taylor c tm.1).coeff (t - j) := by sorry
