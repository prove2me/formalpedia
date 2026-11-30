-- Prove2me | Theorems.hex_b6.hex_5a.Thm_GlobalTheory_EZ_pull_awChains_bijective
-- name    : GlobalTheory.EZ.pull_awChains_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:40:29.502262+00:00
-- url     : https://prove2.me/theorems/b65a5b09-bd11-5bab-bfb8-4f7e268d102f
-- title:
--   EZ: pull aw Chains bijective
-- statement:
--   The EZ construction uses the pull aw Chains bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullAwChainsBijective.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullAwChainsBijective.lean#L40-L42

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalence
import Definitions.hex_3f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperatorsStatement
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCompShuffleHomotopicIdStatement
import Definitions.hex_b4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyHomotopyFormula
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialAlexanderWhitneyHomotopyEquivStatement
import Definitions.hex_2f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EilenbergZilberHomotopyEquivalence
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite AlgebraicTopology
open GlobalTheory GlobalTheory.EZ
universe u v
variable (R : Type) [CommRing R]

theorem GlobalTheory.EZ.pull_awChains_bijective (X : SimplicialObject GlobalTheory.EtC.Spc) (I : GlobalTheory.EtC.Cx R) (k : ℤ) :
    Function.Bijective (GlobalTheory.EtC.cpull (awChains R X) I k) := by sorry
