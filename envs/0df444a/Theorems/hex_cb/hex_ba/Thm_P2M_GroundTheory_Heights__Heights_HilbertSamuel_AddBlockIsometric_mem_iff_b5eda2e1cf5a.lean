-- Prove2me | Theorems.hex_cb.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_mem_iff_b5eda2e1cf5a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_mem_iff_b5eda2e1cf5a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:09:50.063229+00:00
-- url     : https://prove2.me/theorems/cbbae403-be44-5b17-a3bf-d0cf3588d95c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric mem iff b5eda2e1cf5a: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric mem iff b5eda2e1cf5a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric mem iff b5eda2e1cf5a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric mem iff b5eda2e1cf5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L87-L98

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_mem_iff_b5eda2e1cf5a {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) {F : MRing ι} {d : K → ℕ} (hF : IsMultiHomog F d) :
    F ∈ mCoordIdeal y ↔ aeval y F = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«mem_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_mem_iff_b5eda2e1cf5a
