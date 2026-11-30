-- Prove2me | Theorems.hex_b2.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointLength_maximal_and_mult_eq_d00df9dea845
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointLength_maximal_and_mult_eq_d00df9dea845
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:57:08.507691+00:00
-- url     : https://prove2.me/theorems/b23a4b9b-c03e-4e84-8236-956d87e64d38
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Length maximal and mult eq d00df9dea845: P2 M Ground Theory Heights  Heights Vertical Point Length maximal and mult eq d00df9dea845
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Length maximal and mult eq d00df9dea845 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Length maximal and mult eq d00df9dea845 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointLength.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointLength.lean#L14-L28

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_aa.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MultAtPosOfMemDivSupp
import Definitions.hex_92.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointLength

theorem P2M_GroundTheory_Heights__Heights_VerticalPointLength_maximal_and_mult_eq_d00df9dea845 (hCh : VertPointChart.Statement) (hMC : VertPointMultChart.Statement)
    (hSQ : SectionQuotLocal.Statement) {T : Type} [Fintype T] {K' : Type} [Field K'] [NumberField K']
    {y : (Σ _ : Unit, T) → K'} {s : MRing (fun _ : Unit => T)} (hP : IsArithVar (mCoordIdeal y) 1)
    (hs : IsMultiHomog s (fun _ => 1)) (hsP : s ∉ mCoordIdeal y) {W : Ideal (MRing (fun _ : Unit => T))}
    (hW : W ∈ divSupp (mCoordIdeal y) s) :
    (curvePtIdeal y W).IsMaximal ∧
      multAt (mCoordIdeal y ⊔ Ideal.span {s}) W = locLen (curvePtIdeal y W) (sectionQuot y (aeval y s)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointLength».«maximal_and_mult_eq» := P2M_GroundTheory_Heights__Heights_VerticalPointLength_maximal_and_mult_eq_d00df9dea845
