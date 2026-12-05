-- Prove2me | Theorems.hex_78.hex_d3.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N___32b08c866324
-- name    : P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N___32b08c866324
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:35.344871+00:00
-- url     : https://prove2.me/theorems/78d3c2af-bb32-5b00-baed-6ec517f83d78
-- title:
--   P2 M Formalism Fourier Decay Alt P PBL ntop eq N   32b08c866324: P2 M Formalism Fourier Decay Alt P PBL ntop eq N   32b08c866324
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBL ntop eq N   32b08c866324 construction uses the P2 M Formalism Fourier Decay Alt P PBL ntop eq N   32b08c866324 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LenEqLenI.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LenEqLenI.lean#L18-L19

import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_9b.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LenEqLenI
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N___32b08c866324 (S : C.HidaSetting E Wp Wq) : (S.Ntop : ℝ) = S.G.N := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBL».«ntop_eq_N''» := P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N___32b08c866324
