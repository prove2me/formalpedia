-- Prove2me | Theorems.hex_c4.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_mulVec_eq_coordRatio_e86a6e6a30e7
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_mulVec_eq_coordRatio_e86a6e6a30e7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:46.338101+00:00
-- url     : https://prove2.me/theorems/c4586c80-32f1-5b64-abc5-4db91a5e3371
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue mul Vec eq coord Ratio e86a6e6a30e7: P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue mul Vec eq coord Ratio e86a
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue mul Vec eq coord Ratio e86a6e6a30e7 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue mul Vec eq coord Ratio e86a6e6a30e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L32-L40

import Mathlib
import Definitions.hex_5a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineEigenvalue
import Definitions.hex_1c.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVecAtNeZero
import Definitions.hex_62.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix
noncomputable section
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [NumberField E]
omit [NumberField E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_mulVec_eq_coordRatio_e86a6e6a30e7 {h : HermitianForm F E W} {v : Basis ι E W} {x₀ : W}
    {i : InfinitePlace E → ι} (hi : ∀ w, vecAt v x₀ w (i w) ≠ 0) {g : archUnitary h v}
    (hg : g ∈ lineStab h v x₀) (w : InfinitePlace E) :
    ((g : InfinitePlace E → GL ι ℂ) w : Matrix ι ι ℂ) *ᵥ vecAt v x₀ w =
      _root_.GroundTheory.Heights₂.Heights.FiniteCovolume.LineEigenvalue.coordRatio h v x₀ i g w • vecAt v x₀ w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineEigenvalue».«mulVec_eq_coordRatio» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_mulVec_eq_coordRatio_e86a6e6a30e7
