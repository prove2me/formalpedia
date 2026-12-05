-- Prove2me | Theorems.hex_d4.hex_f9.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_psd_mix__3d1c40d72877
-- name    : P2M_Formalism_FourierDecayAlt_P_PBL_psd_mix__3d1c40d72877
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:45.9255+00:00
-- url     : https://prove2.me/theorems/d4f91096-da5c-5477-8b71-69e7c61c6cbb
-- title:
--   P2 M Formalism Fourier Decay Alt P PBL psd mix  3d1c40d72877: P2 M Formalism Fourier Decay Alt P PBL psd mix  3d1c40d72877
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBL psd mix  3d1c40d72877 construction uses the P2 M Formalism Fourier Decay Alt P PBL psd mix  3d1c40d72877 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LamSumPos.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LamSumPos.lean#L60-L67

import Definitions.hex_47.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhypNodes
import Definitions.hex_fe.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LamSumPos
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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}

theorem P2M_Formalism_FourierDecayAlt_P_PBL_psd_mix__3d1c40d72877 {N : Type} [Fintype N] (Y : Finset α) (ω : α → ℝ) (θ κ : N → ℝ) (hθ : ∀ n, 0 ≤ θ n)
    (hκ : ∀ n, 0 ≤ κ n) (Kn : N → α → α → ℂ) (hK : ∀ n, TB.PSDOn Y (Kn n)) :
    TB.PSDOn Y (fun P Q => ∑ n, (θ n : ℂ) * ((ω P : ℂ) * (ω Q : ℂ) * ((κ n : ℂ) * Kn n P Q))) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBL».«psd_mixω» := P2M_Formalism_FourierDecayAlt_P_PBL_psd_mix__3d1c40d72877
