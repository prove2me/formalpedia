-- Prove2me | Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomCharpoly_finiteDimensional_pullField_68df6f1b1484
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomCharpoly_finiteDimensional_pullField_68df6f1b1484
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:45.259136+00:00
-- url     : https://prove2.me/theorems/5c285e2c-11f1-5fd9-af10-ff5148894e8b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Charpoly finite Dimensional pull Field 68df6f1b1484: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Charpoly fi
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Charpoly finite Dimensional pull Field 68df6f1b1484 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Charpoly finite Dimensional pull Field 68df6f1b1484 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormDehomCharpoly.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormDehomCharpoly.lean#L18-L45

import Mathlib
import Definitions.hex_42.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomCharpoly
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_06.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullRatiosAlgebraic
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_bd.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormDehomCharpoly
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomCharpoly

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomCharpoly_finiteDimensional_pullField_68df6f1b1484 (hR : PullRatiosAlgebraic.Statement) {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω} {D : ℕ} {e : K → ℕ}
    {L : Fin (D + 1) → MRing ι} (hA : IsArithVar (mCoordIdeal y) (D + 1)) (hB : Birational y) (he : ∀ k, 1 ≤ e k)
    (hL : ∀ j, IsMultiHomog (L j) e)
    (hz : ∀ z ∈ mcPts (mCoordIdeal y), ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0) :
    FiniteDimensional (pullField y L) Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormDehomCharpoly».«finiteDimensional_pullField» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomCharpoly_finiteDimensional_pullField_68df6f1b1484
