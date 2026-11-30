-- Prove2me | Theorems.hex_c4.hex_e1.Thm_GroundTheory_Automorphic_ratForm_smul_smul_le
-- name    : GroundTheory.Automorphic.ratForm_smul_smul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:42.998683+00:00
-- url     : https://prove2.me/theorems/c4e15949-2b93-5fbb-8cda-3275aef1a79a
-- title:
--   Automorphic: rat Form smul smul le
-- statement:
--   The Automorphic construction uses the rat Form smul smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L470-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L470-L485

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)

theorem GroundTheory.Automorphic.ratForm_smul_smul_le (hreal : ∀ w : InfinitePlace K, w.IsReal) {θ : K}
    (hθ : ∀ (w : InfinitePlace K) (hw : w.IsReal) (v : ι × κ → ℝ), v ≠ 0 →
      0 < ∑ a, ∑ c, v a * v c * embedding_of_isReal hw (θ * traceGram H b a c))
    {z : K ⊗[K] E} {n : K} (hz : conjBase K E K z * z = algebraMap K (K ⊗[K] E) n)
    (x : ι → K ⊗[K] E) :
    (ratForm H θ (z • x) (z • x) : ℝ) ≤ (∑ w, |realEmb hreal w n|) * ratForm H θ x x := by sorry
