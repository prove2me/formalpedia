-- Prove2me | Theorems.hex_aa.hex_72.Thm_P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_glob_pos__e7770684bc90
-- name    : P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_glob_pos__e7770684bc90
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:32.190202+00:00
-- url     : https://prove2.me/theorems/aa729b3f-35a6-503b-bfbd-beceda46e190
-- title:
--   P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas glob pos  e7770684bc90: P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas glob pos  e7770684bc90
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas glob pos  e7770684bc90 construction uses the P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas glob pos  e7770684bc90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ProdOfFnMap.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ProdOfFnMap.lean#L32-L35

import Definitions.hex_2d.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ToStdAppendBlk
import Definitions.hex_0e.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProdOfFnMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LiftDegreeLemmas
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField Formalism.FourierDecayAlt.P.PBL
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_glob_pos__e7770684bc90 (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀) : 0 < S.G.g ∧ 0 < S.G.ka := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LiftDegreeLemmas».«glob_pos'» := P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_glob_pos__e7770684bc90
