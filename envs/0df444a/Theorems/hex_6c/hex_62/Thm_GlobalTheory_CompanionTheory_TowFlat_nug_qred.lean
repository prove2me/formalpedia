-- Prove2me | Theorems.hex_6c.hex_62.Thm_GlobalTheory_CompanionTheory_TowFlat_nug_qred
-- name    : GlobalTheory.CompanionTheory.TowFlat.nug_qred
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:27.363269+00:00
-- url     : https://prove2.me/theorems/6c625dd4-d70f-5f7a-904c-8f5a9c0f27db
-- title:
--   Tow Flat: nug qred
-- statement:
--   The Tow Flat construction uses the nug qred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L46-L54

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

theorem GlobalTheory.CompanionTheory.TowFlat.nug_qred {K L : Cx.{1} W} {c a : ℕ} (f : Cx.Hom K (quo l L c) (RingHom.id W)) (h : a ≤ c)
    (hk : ∀ i (x : K.X i), ((l : W) ^ c) • x = 0) (i : ℕ) (x : (quo l K a).X i) :
    (nug l L h).f i ((qred l f h).f i x) = f.f i ((mulc l K h hk).f i x) := by sorry
