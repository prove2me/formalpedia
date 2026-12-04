-- Prove2me | Theorems.hex_be.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_CrisOne___one_6273081e55a4
-- name    : P2M_GlobalTheory_CompanionTheory_CrisOne___one_6273081e55a4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:16.716828+00:00
-- url     : https://prove2.me/theorems/be4facdc-c785-540e-87d2-86c217385375
-- title:
--   P2 M Global Theory Companion Theory Cris One   one 6273081e55a4: P2 M Global Theory Companion Theory Cris One   one 6273081e55a4
-- statement:
--   The P2 M Global Theory Companion Theory Cris One   one 6273081e55a4 construction uses the P2 M Global Theory Companion Theory Cris One   one 6273081e55a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHClsEq.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHClsEq.lean#L29-L31

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_46.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHClsEq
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisOne
universe w w' v u v' u'

theorem P2M_GlobalTheory_CompanionTheory_CrisOne___one_6273081e55a4 {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (k : Bool) (n : ℕ) :
    β F κ k n 0 (CH.oneH (OcA F κ k n)) = CH.oneH (AcrEl (F.pt κ) n) := by sorry

alias «GlobalTheory».«CompanionTheory».«CrisOne».«β_one» := P2M_GlobalTheory_CompanionTheory_CrisOne___one_6273081e55a4
