-- Prove2me | Theorems.hex_6a.hex_28.Thm_P2M_Formalism_FourierDecayAlt_P_PBASM_lenI_pos__fc5d090c2869
-- name    : P2M_Formalism_FourierDecayAlt_P_PBASM_lenI_pos__fc5d090c2869
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:15.651429+00:00
-- url     : https://prove2.me/theorems/6a28af5c-c96c-5c41-90db-f3246ef49898
-- title:
--   P2 M Formalism Fourier Decay Alt P PBASM len I pos  fc5d090c2869: P2 M Formalism Fourier Decay Alt P PBASM len I pos  fc5d090c2869
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBASM len I pos  fc5d090c2869 construction uses the P2 M Formalism Fourier Decay Alt P PBASM len I pos  fc5d090c2869 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThresholdsPositive.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThresholdsPositive.lean#L49-L57

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_75.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_PBASM_lenI_pos__fc5d090c2869 (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀) (hS : 0 < S.f) : 0 < S.G.lenI := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBASM».«lenI_pos'» := P2M_Formalism_FourierDecayAlt_P_PBASM_lenI_pos__fc5d090c2869
