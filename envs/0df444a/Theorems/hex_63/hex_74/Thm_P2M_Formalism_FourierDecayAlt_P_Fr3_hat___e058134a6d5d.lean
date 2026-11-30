-- Prove2me | Theorems.hex_63.hex_74.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_hat___e058134a6d5d
-- name    : P2M_Formalism_FourierDecayAlt_P_Fr3_hat___e058134a6d5d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T13:01:05.347522+00:00
-- url     : https://prove2.me/theorems/63741def-8e8c-4b80-ab28-1092784e6e03
-- title:
--   P2 M Formalism Fourier Decay Alt P Fr3 hat   e058134a6d5d: P2 M Formalism Fourier Decay Alt P Fr3 hat   e058134a6d5d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Fr3 hat   e058134a6d5d construction uses the P2 M Formalism Fourier Decay Alt P Fr3 hat   e058134a6d5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/L0ConstantPartCommute.lean#L151-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/L0ConstantPartCommute.lean#L151-L152

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr3
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
  {r : ℕ} {L : LevelData A r} {f : FrameData S A}

theorem P2M_Formalism_FourierDecayAlt_P_Fr3_hat___e058134a6d5d (hf : IsFrame L f) {Y : ℂ} (hY : Y ∈ f.reg) : f.hatT Y 1 1 = io L.GG * f.x Y := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Fr3».«hat_τ» := P2M_Formalism_FourierDecayAlt_P_Fr3_hat___e058134a6d5d
