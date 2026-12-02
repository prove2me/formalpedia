-- Prove2me | Theorems.hex_9b.hex_5f.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_prj_H
-- name    : GlobalTheory.CompanionTheory.TowFlat.redg_prj_H
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:23.379572+00:00
-- url     : https://prove2.me/theorems/9b5f1d8b-f459-5955-92b5-db9a31709e9b
-- title:
--   Tow Flat: redg prj H
-- statement:
--   The Tow Flat construction uses the redg prj H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L30-L33

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable {l : ℕ}

theorem GlobalTheory.CompanionTheory.TowFlat.redg_prj_H (K : Cx.{1} W) {b c : ℕ} (hb : b ≤ c) (j : ℕ) (x : K.H j) :
    (redg l K hb).mapH j ((prj l K c).mapH j x) = (prj l K b).mapH j x := by sorry
