-- Prove2me | Theorems.hex_9c.hex_44.Thm_GlobalTheory_CompanionTheory_ThTot_SchwT_sb_tensor
-- name    : GlobalTheory.CompanionTheory.ThTot.SchwT.sb_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:19:56.085752+00:00
-- url     : https://prove2.me/theorems/9c44c51d-fab0-57e4-b803-94f50f9c668e
-- title:
--   Schw T: sb tensor
-- statement:
--   The Schw T construction uses the sb tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L145-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L145-L182

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzTensorDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.ThTot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.SchwT
variable {R : Type} {tR : TopologicalSpace R} {r s p : ℕ}

theorem GlobalTheory.CompanionTheory.ThTot.SchwT.sb_tensor {g : (Fin r → Fin p → R) → ℂ} {g' : (Fin s → Fin p → R) → ℂ}
    (hg : g ∈ GlobalTheory.WeilM.SB (Fin r → Fin p → R)) (hg' : g' ∈ GlobalTheory.WeilM.SB (Fin s → Fin p → R)) :
    (fun u : Fin (r + s) → Fin p → R =>
      g (fun i j => u (Fin.castAdd s i) j) * g' (fun i j => u (Fin.natAdd r i) j)) ∈
      GlobalTheory.WeilM.SB (Fin (r + s) → Fin p → R) := by sorry
