-- Prove2me | Theorems.hex_b4.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_BetaCmp___cmp_65b1d69d383e
-- name    : P2M_GlobalTheory_CompanionTheory_BetaCmp___cmp_65b1d69d383e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:15.661051+00:00
-- url     : https://prove2.me/theorems/b451b980-b6fa-5242-8ce1-082ac42b665c
-- title:
--   P2 M Global Theory Companion Theory Beta Cmp   cmp 65b1d69d383e: P2 M Global Theory Companion Theory Beta Cmp   cmp 65b1d69d383e
-- statement:
--   The P2 M Global Theory Companion Theory Beta Cmp   cmp 65b1d69d383e construction uses the P2 M Global Theory Companion Theory Beta Cmp   cmp 65b1d69d383e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientMapFactor.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuotientMapFactor.lean#L24-L35

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_33.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapFactor
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BetaCmp

theorem P2M_GlobalTheory_CompanionTheory_BetaCmp___cmp_65b1d69d383e : ∀ {l : ℕ} [Fact l.Prime], ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (n j : ℕ) (x : Hc F κ false n j), β F κ true n j ((cmpMor F κ n).pull j x) = β F κ false n j x := by sorry

alias «GlobalTheory».«CompanionTheory».«BetaCmp».«β_cmp» := P2M_GlobalTheory_CompanionTheory_BetaCmp___cmp_65b1d69d383e
