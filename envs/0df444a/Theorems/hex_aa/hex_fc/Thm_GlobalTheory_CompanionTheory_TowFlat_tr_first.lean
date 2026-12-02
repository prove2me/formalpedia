-- Prove2me | Theorems.hex_aa.hex_fc.Thm_GlobalTheory_CompanionTheory_TowFlat_tr_first
-- name    : GlobalTheory.CompanionTheory.TowFlat.tr_first
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:21.643303+00:00
-- url     : https://prove2.me/theorems/aafcd08b-85ed-5f07-bc41-a2b7ca2e406f
-- title:
--   Tow Flat: tr first
-- statement:
--   The Tow Flat construction uses the tr first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L119-L125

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
variable (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W))

theorem GlobalTheory.CompanionTheory.TowFlat.tr_first {a c : ℕ} (hb : a ≤ a + 1) (h : a + 1 ≤ c) (h' : a ≤ c) (i : ℕ) (x : (quo l (Kt a) a).X i) :
    (tr l Kt ψ hb h).f i ((qred l (ψ a) (le_refl a)).f i x) = (tr l Kt ψ (le_refl a) h').f i x := by sorry
