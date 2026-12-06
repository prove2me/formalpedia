-- Prove2me | Theorems.hex_a7.hex_92.Thm_P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB__2d85b9e6e796
-- name    : P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB__2d85b9e6e796
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:31.319518+00:00
-- url     : https://prove2.me/theorems/a7927448-e268-5eeb-98d6-e045df3fd507
-- title:
--   P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas norm lam B  2d85b9e6e796: P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas norm lam B  2d85b9e6e796
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas norm lam B  2d85b9e6e796 construction uses the P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas norm lam B  2d85b9e6e796 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L28-L31

import Definitions.hex_0e.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProdOfFnMap
import Definitions.hex_13.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalBuiltPlaces
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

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

theorem P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB__2d85b9e6e796 (S : C.HidaSetting E Wp Wq) (hg : 0 < S.G.g) (b s : ℕ) :
    ‖lamB S b s‖ = (2 * Real.pi / S.G.g) ^ (-(S6.nuBlock S.G.r b s)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LiftDegreeLemmas».«norm_lamB'» := P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB__2d85b9e6e796
