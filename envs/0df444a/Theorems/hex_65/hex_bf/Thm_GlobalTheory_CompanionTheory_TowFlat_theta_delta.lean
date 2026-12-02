-- Prove2me | Theorems.hex_65.hex_bf.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_delta
-- name    : GlobalTheory.CompanionTheory.TowFlat.theta_delta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:20.49996+00:00
-- url     : https://prove2.me/theorems/65bfee41-f3fd-5255-b7ef-f5184c02d5a2
-- title:
--   Tow Flat: theta delta
-- statement:
--   The Tow Flat construction uses the theta delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L193-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L193-L197

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_60.hex_11.Thm_GlobalTheory_CompanionTheory_TowFlat_ses_flat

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
variable {l Kt ψ}

theorem GlobalTheory.CompanionTheory.TowFlat.theta_delta (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j a b c : ℕ) (hc : a + b = c) (x : (Kt b).H j) :
    theta l Kt ψ (j + 1) (le_left hc) (deltaG hF hq j a b c hc x) =
      cn (ses_flat (hF c) hc (le_left hc) (fun i => (hF c i).1)) j (theta l Kt ψ j (le_right hc) x) := by sorry
