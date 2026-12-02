-- Prove2me | Theorems.hex_c2.hex_54.Thm_GlobalTheory_CompanionTheory_TowFlat_nu_rT
-- name    : GlobalTheory.CompanionTheory.TowFlat.nu_rT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:21.174981+00:00
-- url     : https://prove2.me/theorems/c25407f2-acd8-5600-bbe0-b38c67b17f0a
-- title:
--   Tow Flat: nu r T
-- statement:
--   The Tow Flat construction uses the nu r T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L225-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean#L225-L243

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
variable {l Kt ψ}
variable (hψ : ∀ n j, Function.Bijective ((ψ n).mapH j))

theorem GlobalTheory.CompanionTheory.TowFlat.nu_rT (hF : ∀ c, FlatL l c (Kt c)) (j a c : ℕ) (h : a ≤ c) (y : (Kt (a + 1)).H j) :
    (tsys l Kt ψ hψ j).r c (nuT (ψ := ψ) hF j (a + 1) (c + 1) y) =
      nuT (ψ := ψ) hF j a c ((tsys l Kt ψ hψ j).r a y) := by sorry
