-- Prove2me | Theorems.hex_d8.hex_64.Thm_P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_lenI_pos__f3bf71c4c88e
-- name    : P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_lenI_pos__f3bf71c4c88e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:11:23.044849+00:00
-- url     : https://prove2.me/theorems/d864ce08-3d79-57ee-89a9-1814dd06ceec
-- title:
--   P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len I pos  f3bf71c4c88e: P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len I pos  f3bf71c4c88e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len I pos  f3bf71c4c88e construction uses the P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len I pos  f3bf71c4c88e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L36-L41

import Definitions.hex_0e.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProdOfFnMap
import Definitions.hex_13.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalBuiltPlaces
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
variable {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_lenI_pos__f3bf71c4c88e (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀) (v : Fin S.f) : 0 < S.G.lenI := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LiftDegreeLemmas».«lenI_pos'» := P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_lenI_pos__f3bf71c4c88e
