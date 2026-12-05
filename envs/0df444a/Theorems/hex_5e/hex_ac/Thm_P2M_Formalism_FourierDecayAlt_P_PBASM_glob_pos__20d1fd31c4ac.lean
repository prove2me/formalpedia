-- Prove2me | Theorems.hex_5e.hex_ac.Thm_P2M_Formalism_FourierDecayAlt_P_PBASM_glob_pos__20d1fd31c4ac
-- name    : P2M_Formalism_FourierDecayAlt_P_PBASM_glob_pos__20d1fd31c4ac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:51.707505+00:00
-- url     : https://prove2.me/theorems/5eac8cea-b784-5a75-9849-186d68f5981a
-- title:
--   P2 M Formalism Fourier Decay Alt P PBASM glob pos  20d1fd31c4ac: P2 M Formalism Fourier Decay Alt P PBASM glob pos  20d1fd31c4ac
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBASM glob pos  20d1fd31c4ac construction uses the P2 M Formalism Fourier Decay Alt P PBASM glob pos  20d1fd31c4ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThresholdsPositive.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThresholdsPositive.lean#L45-L47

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

theorem P2M_Formalism_FourierDecayAlt_P_PBASM_glob_pos__20d1fd31c4ac (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀) : 0 < S.G.g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBASM».«glob_pos'» := P2M_Formalism_FourierDecayAlt_P_PBASM_glob_pos__20d1fd31c4ac
