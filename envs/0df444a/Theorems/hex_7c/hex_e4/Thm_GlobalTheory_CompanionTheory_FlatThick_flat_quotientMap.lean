-- Prove2me | Theorems.hex_7c.hex_e4.Thm_GlobalTheory_CompanionTheory_FlatThick_flat_quotientMap
-- name    : GlobalTheory.CompanionTheory.FlatThick.flat_quotientMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:47:16.185504+00:00
-- url     : https://prove2.me/theorems/7ce4b626-3692-5ef9-8dda-37dbbfca456a
-- title:
--   Flat Thick: flat quotient Map
-- statement:
--   The Flat Thick construction uses the flat quotient Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatThickeningQuotient.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatThickeningQuotient.lean#L16-L34

import Mathlib
import Definitions.hex_69.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_RedMk
import Definitions.hex_35.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatThickeningQuotient
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatThick
open TensorProduct
set_option backward.isDefEq.respectTransparency true

theorem GlobalTheory.CompanionTheory.FlatThick.flat_quotientMap {P B : Type} [CommRing P] [CommRing B] [Algebra P B] [Module.Flat P B] (I₀ : Ideal P) :
    (Ideal.quotientMap (I₀.map (algebraMap P B)) (algebraMap P B) Ideal.le_comap_map :
      P ⧸ I₀ →+* B ⧸ I₀.map (algebraMap P B)).Flat := by sorry
