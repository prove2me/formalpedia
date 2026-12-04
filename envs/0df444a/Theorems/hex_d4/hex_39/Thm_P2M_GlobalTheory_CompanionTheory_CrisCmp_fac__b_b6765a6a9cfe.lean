-- Prove2me | Theorems.hex_d4.hex_39.Thm_P2M_GlobalTheory_CompanionTheory_CrisCmp_fac__b_b6765a6a9cfe
-- name    : P2M_GlobalTheory_CompanionTheory_CrisCmp_fac__b_b6765a6a9cfe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:48:53.106794+00:00
-- url     : https://prove2.me/theorems/d439eac1-1aff-55b5-a9d9-ca98d543de07
-- title:
--   P2 M Global Theory Companion Theory Cris Cmp fac  b b6765a6a9cfe: P2 M Global Theory Companion Theory Cris Cmp fac  b b6765a6a9cfe
-- statement:
--   The P2 M Global Theory Companion Theory Cris Cmp fac  b b6765a6a9cfe construction uses the P2 M Global Theory Companion Theory Cris Cmp fac  b b6765a6a9cfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedCmp.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedCmp.lean#L24-L25

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_0d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedCmp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisCmp
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)

theorem P2M_GlobalTheory_CompanionTheory_CrisCmp_fac__b_b6765a6a9cfe (n : ℕ) :
    (Ideal.Quotient.factor (S := JJ false (base l) n) (T := JJ true (base l) n) le_sup_right).comp (κb κ false n) = κb κ true n := by sorry

alias «GlobalTheory».«CompanionTheory».«CrisCmp».«fac_κb» := P2M_GlobalTheory_CompanionTheory_CrisCmp_fac__b_b6765a6a9cfe
