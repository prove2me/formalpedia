-- Prove2me | Theorems.hex_82.hex_14.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_qred
-- name    : GlobalTheory.CompanionTheory.TowFlat.redg_qred
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:24.729012+00:00
-- url     : https://prove2.me/theorems/821461fb-a156-4832-afc1-1a938cab1a49
-- title:
--   Tow Flat: redg qred
-- statement:
--   The Tow Flat construction uses the redg qred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L21-L28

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

theorem GlobalTheory.CompanionTheory.TowFlat.redg_qred {K L : Cx.{1} W} {c : ℕ} (f : Cx.Hom K (quo l L c) (RingHom.id W)) {b b' : ℕ} (hbb : b ≤ b')
    (hb : b' ≤ c) (i : ℕ) (x : (quo l K b').X i) :
    (redg l L hbb).f i ((qred l f hb).f i x) = (qred l f (hbb.trans hb)).f i ((redg l K hbb).f i x) := by sorry
