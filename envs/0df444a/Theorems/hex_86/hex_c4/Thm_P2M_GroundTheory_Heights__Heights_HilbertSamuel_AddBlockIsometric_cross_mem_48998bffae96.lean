-- Prove2me | Theorems.hex_86.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_cross_mem_48998bffae96
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_cross_mem_48998bffae96
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:21.484537+00:00
-- url     : https://prove2.me/theorems/86c4cb30-2217-5c33-9697-4619b491eb8c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric cross mem 48998bffae96: P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric cross mem 48998bffae96
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric cross mem 48998bffae96 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Add Block Isometric cross mem 48998bffae96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L140-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAddBlockIsometric.lean#L140-L161

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
import Theorems.hex_b1.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_SectionCycle_cross_mem_b4bbd6c8875a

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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_cross_mem_48998bffae96 {N : ℕ} {y : (Σ k, ι k) → Ω} {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {m : ℕ} {v : Fin N → Ω} {i i' : Fin N}
    {G H G' H' : MRing ι} (r : IsRep y A.a m (v i) G H) (r' : IsRep y A.a m (v i') G' H') :
    (X ⟨none, i⟩ : MRing (addIdx ι N)) * rename (oldV N) H * rename (oldV N) G' -
      X ⟨none, i'⟩ * rename (oldV N) H' * rename (oldV N) G ∈ mCoordIdeal (addBlock y v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AddBlockIsometric».«cross_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_cross_mem_48998bffae96
