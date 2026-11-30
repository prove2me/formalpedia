-- Prove2me | Theorems.hex_95.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integrable_monoForm_488fe8fe78be
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integrable_monoForm_488fe8fe78be
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:08.138492+00:00
-- url     : https://prove2.me/theorems/955db1a7-b0b5-5682-8ad1-524ba60e4c83
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integrable mono Form 488fe8fe78be: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integrable mono Form 488fe8fe78
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integrable mono Form 488fe8fe78be construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree integrable mono Form 488fe8fe78be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L88-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L88-L119

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integrable_monoForm_488fe8fe78be (D n : ℕ) (i j : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card) :
    Integrable (fun z => starRingEnd ℂ (secFun (monoForm D n i) z) * secFun (monoForm D n j) z *
      (wgt (fsMetric (Ix (Fin (D + 1)))) n z : ℂ)) (gaussMeasure (Ix (Fin (D + 1)))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«integrable_monoForm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integrable_monoForm_488fe8fe78be
