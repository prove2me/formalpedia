-- Prove2me | Theorems.hex_82.hex_cb.Thm_Formalism_FourierDecayAlt_P_PBB_pair_sum
-- name    : Formalism.FourierDecayAlt.P.PBB.pair_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:24.607364+00:00
-- url     : https://prove2.me/theorems/82cbfd1b-544c-5ac6-8c08-e7c6ec214c67
-- title:
--   PBB: pair sum
-- statement:
--   The PBB construction uses the pair sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBBLiftV.lean#L134-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBBLiftV.lean#L134-L143

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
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

theorem Formalism.FourierDecayAlt.P.PBB.pair_sum {ι : Type} (s : Finset ι) (p q a b : ι → ℝ) (hp : ∑ x ∈ s, p x = 1) (hq : ∑ x ∈ s, q x = 1) :
    ∑ x ∈ s, ∑ y ∈ s, p x * q y * ((a x + b y) / 2) = ((∑ x ∈ s, p x * a x) + ∑ y ∈ s, q y * b y) / 2 := by sorry
