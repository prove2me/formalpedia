-- Prove2me | Theorems.hex_85.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_coordRatio_ne_zero_b8b7e7325bee
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_coordRatio_ne_zero_b8b7e7325bee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:55.54696+00:00
-- url     : https://prove2.me/theorems/85ccb921-5644-5ebc-a982-c5faa8333385
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue coord Ratio ne zero b8b7e7325bee: P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue coord Ratio ne zero b8b7e7325b
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue coord Ratio ne zero b8b7e7325bee construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue coord Ratio ne zero b8b7e7325bee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L42-L52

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_coordRatio_ne_zero_b8b7e7325bee {h : HermitianForm F E W} {v : Basis ι E W} {x₀ : W}
    {i : InfinitePlace E → ι} (hi : ∀ w, vecAt v x₀ w (i w) ≠ 0) {g : archUnitary h v}
    (hg : g ∈ lineStab h v x₀) (w : InfinitePlace E) : _root_.GroundTheory.Heights₂.Heights.FiniteCovolume.LineEigenvalue.coordRatio h v x₀ i g w ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineEigenvalue».«coordRatio_ne_zero» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_coordRatio_ne_zero_b8b7e7325bee
