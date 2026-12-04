-- Prove2me | Theorems.hex_c7.hex_16.Thm_P2M_Formalism_FourierDecayAlt_P_FormNormSumIdentities_rd_pos__7ffb79bce484
-- name    : P2M_Formalism_FourierDecayAlt_P_FormNormSumIdentities_rd_pos__7ffb79bce484
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:20:20.097856+00:00
-- url     : https://prove2.me/theorems/c716f16f-a10e-5c2e-91c5-5dab16ba00f6
-- title:
--   P2 M Formalism Fourier Decay Alt P Form Norm Sum Identities rd pos  7ffb79bce484: P2 M Formalism Fourier Decay Alt P Form Norm Sum Identities rd pos  7ffb79bce484
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Form Norm Sum Identities rd pos  7ffb79bce484 construction uses the P2 M Formalism Fourier Decay Alt P Form Norm Sum Identities rd pos  7ffb79bce484 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L69-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L69-L69

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_bd.hex_c4.Thm_P2M_Formalism_FourierDecayAlt_P_Jx5_rd_pos__157dd2cb063d
import Theorems.hex_64.hex_f7.Thm_P2M_Formalism_FourierDecayAlt_P_PBD_rd_pos__cb5bba46fb5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem P2M_Formalism_FourierDecayAlt_P_FormNormSumIdentities_rd_pos__7ffb79bce484 : 0 < S6.rd E := by sorry

alias «Formalism».«FourierDecayAlt».«P».«FormNormSumIdentities».«rd_pos'» := P2M_Formalism_FourierDecayAlt_P_FormNormSumIdentities_rd_pos__7ffb79bce484
