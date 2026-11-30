-- Prove2me | Theorems.hex_7a.hex_77.Thm_P2M_Formalism_FourierDecayAlt_P_NFRO_radR_zero__8452946e26e3
-- name    : P2M_Formalism_FourierDecayAlt_P_NFRO_radR_zero__8452946e26e3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:27.269431+00:00
-- url     : https://prove2.me/theorems/7a77ef0d-d58b-5d15-a2d7-218ee45a4eaa
-- title:
--   P2 M Formalism Fourier Decay Alt P NFRO rad R zero  8452946e26e3: P2 M Formalism Fourier Decay Alt P NFRO rad R zero  8452946e26e3
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFRO rad R zero  8452946e26e3 construction uses the P2 M Formalism Fourier Decay Alt P NFRO rad R zero  8452946e26e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NfRadOrder0OfRadRed.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NfRadOrder0OfRadRed.lean#L55-L58

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem P2M_Formalism_FourierDecayAlt_P_NFRO_radR_zero__8452946e26e3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : (Fin r → ℂ) × ℂ) :
    radR k r z z' μsec (0 : Fn k r E) x = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFRO».«radR_zero'» := P2M_Formalism_FourierDecayAlt_P_NFRO_radR_zero__8452946e26e3
