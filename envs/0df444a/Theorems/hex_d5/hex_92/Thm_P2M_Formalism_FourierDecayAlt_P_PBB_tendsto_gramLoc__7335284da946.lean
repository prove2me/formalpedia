-- Prove2me | Theorems.hex_d5.hex_92.Thm_P2M_Formalism_FourierDecayAlt_P_PBB_tendsto_gramLoc__7335284da946
-- name    : P2M_Formalism_FourierDecayAlt_P_PBB_tendsto_gramLoc__7335284da946
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:50:38.402215+00:00
-- url     : https://prove2.me/theorems/d5922f2f-9ecd-5c83-a2fe-1ca4af9da273
-- title:
--   P2 M Formalism Fourier Decay Alt P PBB tendsto gram Loc  7335284da946: P2 M Formalism Fourier Decay Alt P PBB tendsto gram Loc  7335284da946
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBB tendsto gram Loc  7335284da946 construction uses the P2 M Formalism Fourier Decay Alt P PBB tendsto gram Loc  7335284da946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoLevelNormOfRegularization.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoLevelNormOfRegularization.lean#L104-L108

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_e1.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoLevelNormOfRegularization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
variable (S : C.HidaSetting E Wp Wq) (RR : ℕ → Fin S.f → ℝ → ℕ → List C.Letter → C.LPt → C.LPt → ℂ)
  (hconv : ∀ v ε, 0 < ε → ∀ i a, D.AdmAt S v a → ∀ p q,
    Tendsto (fun n => RR n v ε i a p q) atTop (𝓝 ((S.pd v).RR ε i a p q)))
include hconv

theorem P2M_Formalism_FourierDecayAlt_P_PBB_tendsto_gramLoc__7335284da946 (v : Fin S.f) (ε : ℝ) (hε : 0 < ε) (i : ℕ) (a : List C.Letter) (ha : D.AdmAt S v a)
    (p q : C.LPt) :
    Tendsto (fun n => ((√(C.nLoc S.G.k S.G.r S.fr (S.pd v).G p) * √(C.nLoc S.G.k S.G.r S.fr (S.pd v).G q) : ℝ) : ℂ) *
      RR n v ε i a p q) atTop (𝓝 (S.gramLoc v ε i a p q)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBB».«tendsto_gramLoc'» := P2M_Formalism_FourierDecayAlt_P_PBB_tendsto_gramLoc__7335284da946
