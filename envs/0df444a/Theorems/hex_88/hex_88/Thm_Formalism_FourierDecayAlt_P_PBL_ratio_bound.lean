-- Prove2me | Theorems.hex_88.hex_88.Thm_Formalism_FourierDecayAlt_P_PBL_ratio_bound
-- name    : Formalism.FourierDecayAlt.P.PBL.ratio_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:45:25.946229+00:00
-- url     : https://prove2.me/theorems/88888042-44bc-5343-b004-e06388fe88be
-- title:
--   PBL: ratio bound
-- statement:
--   The PBL construction uses the ratio bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RatioBound.lean#L246-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RatioBound.lean#L246-L270

import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_c2.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RatioBound
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBL.ratio_bound {K : ℕ} (ys : Fin K → ℝ) (Pv qv : ℝ → ℝ) (Λ T Γ sa B Xc : ℝ) (hΓ : 0 < Γ) (hsa : 0 < sa)
    (hq : ∀ b, 0 < qv (ys b)) (hP : ∀ b, Pv (ys b) ≠ 0) (hP' : ∀ b, Pv (ys b + 1) ≠ 0)
    (hnode : ∀ b, |Pv (ys b) * Pv (ys b + 1)| / qv (ys b) ≤ B ^ 2) (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hB0 : 0 ≤ B)
    (hX : Λ * T ^ K * B ^ K ≤ Xc ^ K) :
    (Λ * T ^ K * (1 / (Γ * sa))) ^ 2 / ((∏ b, qv (ys b)) * (1 / (Γ * ((∏ b, |Pv (ys b)|) * sa))) *
      (1 / (Γ * ((∏ b, |Pv (ys b + 1)|) * sa)))) ≤ (Xc ^ K) ^ 2 := by sorry
