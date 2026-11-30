-- Prove2me | Theorems.hex_72.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_logNorm_eq_d7e30eb24a9b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_logNorm_eq_d7e30eb24a9b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:28:35.086212+00:00
-- url     : https://prove2.me/theorems/7214c75c-d921-5acb-8e01-22cb05bc7505
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle log Norm eq d7e30eb24a9b: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle log Norm eq d7e30eb24a9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle log Norm eq d7e30eb24a9b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Coeff Cycle log Norm eq d7e30eb24a9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L92-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCoeffCycle.lean#L92-L156

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockCoeffCycle
variable {κ : Type} [Fintype κ]
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_logNorm_eq_d7e30eb24a9b {x : Ix κ → Ω} {B : Matrix (Ix κ) (Ix κ) ℚ} {m m' : ConeMetric ℂ (Ix κ)} {c : κ}
    {l : Ix κ → ℤ} (hB : IsInvMat B) (hm' : ∀ z, m'.ρ (matActC B z) = m.ρ z)
    (hl : x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j) {z : (Σ k, FinTwoTypeFamily κ k) → ℂ}
    (hz : z ∈ mcPts (twoBlockIdeal x (matAct B x))) :
    logNorm (blockLine m' 1) (twoBlockNum l) z = logNorm (blockLine m 0) (twoBlockDen c) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockCoeffCycle».«logNorm_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockCoeffCycle_logNorm_eq_d7e30eb24a9b
