-- Prove2me | Theorems.hex_5d.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_ConeHypersurfaceDim_finite_of_rel_a55fa66cd0f2
-- name    : P2M_GroundTheory_Heights__Heights_ConeHypersurfaceDim_finite_of_rel_a55fa66cd0f2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:58.593569+00:00
-- url     : https://prove2.me/theorems/5d0ed6ca-dadd-586e-800c-7d60675bafb2
-- title:
--   P2 M Ground Theory Heights  Heights Cone Hypersurface Dim finite of rel a55fa66cd0f2: P2 M Ground Theory Heights  Heights Cone Hypersurface Dim finite of rel a55fa66cd0f2
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Hypersurface Dim finite of rel a55fa66cd0f2 construction uses the P2 M Ground Theory Heights  Heights Cone Hypersurface Dim finite of rel a55fa66cd0f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeHypersurfaceDim.lean#L16-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeHypersurfaceDim.lean#L16-L104

import Mathlib
import Definitions.hex_1d.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeHypersurfaceDim
import Definitions.hex_f5.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeProjHyperplaneDim
import Definitions.hex_30.hex_f7.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_Dimension
import Definitions.hex_64.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeHypersurfaceDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsGoodProj segre)
open GroundTheory.Heights₂.Heights.ConeHypersurfaceDim

theorem P2M_GroundTheory_Heights__Heights_ConeHypersurfaceDim_finite_of_rel_a55fa66cd0f2 {n m : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (L : Fin m → MvPolynomial (Fin n) ℂ) (r : Fin n → ℕ) (hr : ∀ i, 0 < r i)
    (H : Fin n → Fin m → MvPolynomial (Fin n) ℂ) (hH : ∀ i j, (H i j).totalDegree ≤ r i - 1)
    (hrel : ∀ i, X i ^ r i - ∑ j, L j * H i j ∈ I) :
    RingHom.Finite ((Ideal.Quotient.mk I).comp (aeval (R := ℂ) L).toRingHom) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeHypersurfaceDim».«finite_of_rel» := P2M_GroundTheory_Heights__Heights_ConeHypersurfaceDim_finite_of_rel_a55fa66cd0f2
