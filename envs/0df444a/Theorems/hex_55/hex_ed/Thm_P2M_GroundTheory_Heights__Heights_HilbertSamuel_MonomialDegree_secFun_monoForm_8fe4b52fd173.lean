-- Prove2me | Theorems.hex_55.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_secFun_monoForm_8fe4b52fd173
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_secFun_monoForm_8fe4b52fd173
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:19.904228+00:00
-- url     : https://prove2.me/theorems/55ed9918-bb3e-467d-9e2d-abf685200e45
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree sec Fun mono Form 8fe4b52fd173: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree sec Fun mono Form 8fe4b52fd173
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree sec Fun mono Form 8fe4b52fd173 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree sec Fun mono Form 8fe4b52fd173 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L57-L60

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_secFun_monoForm_8fe4b52fd173 (D n : ℕ) (i : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card)
    (z : Ix (Fin (D + 1)) → ℂ) : secFun (monoForm D n i) z = monoC (adtEnum D n i) (z ∘ blockEquiv D) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«secFun_monoForm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_secFun_monoForm_8fe4b52fd173
