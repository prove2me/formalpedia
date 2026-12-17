-- Prove2me | Theorems.hex_7d.hex_b9.Thm_GlobalTheory_FormalAlg_TowerH1_rs_mem
-- name    : GlobalTheory.FormalAlg.TowerH1.rs_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:14:16.606205+00:00
-- url     : https://prove2.me/theorems/7db9634d-bfe4-56e3-a347-a166adc3311e
-- title:
--   Tower H1: rs mem
-- statement:
--   The Tower H1 construction uses the rs mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningTowerCechH1Uniform.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningTowerCechH1Uniform.lean#L61-L68

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_e7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormOfOverlapIdealPowThickeningStatement
import Definitions.hex_7e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormKilledByPowerOfTripleChartProductStatement
import Definitions.hex_a6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftedRatiosEvalIdealMulEqZeroSuccStatement
import Definitions.hex_ec.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormChartChangeCoeffIdealPowStatement
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosProjectiveRelationsStatement
import Definitions.hex_42.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformSerreVanishingCechCocyclesStatement
import Definitions.hex_0c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerCechH1Uniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalAlg GlobalTheory.FormalAlg.TowerH1
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}

theorem GlobalTheory.FormalAlg.TowerH1.rs_mem (e : ℕ) (J : Ideal R) {U V : (Y e).left.Opens} (h : V ≤ U) {x : Γ((Y e).left, U)}
    (hx : x ∈ towerIdeal Y e J U) : rs (Y e).left h x ∈ towerIdeal Y e J V := by sorry
