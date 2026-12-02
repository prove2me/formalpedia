-- Prove2me | Theorems.hex_da.hex_90.Thm_GlobalTheory_CompanionTheory_ChernSys_inv_cech
-- name    : GlobalTheory.CompanionTheory.ChernSys.inv_cech
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:27:25.49867+00:00
-- url     : https://prove2.me/theorems/da905a38-f12d-5fd8-a153-697592149d02
-- title:
--   Chern Sys: inv cech
-- statement:
--   The Chern Sys construction uses the inv cech property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernClassCompatibleSystem.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernClassCompatibleSystem.lean#L10-L18

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_43.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernClassCompatibleSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChernSys

theorem GlobalTheory.CompanionTheory.ChernSys.inv_cech (hpt : CrystallineSemistableComparison.E.CechPt) (l : ℕ) {Y X : Scheme.{0}} (f : Y ⟶ X)
    (hl : IsUnit (l : Γ(X, ⊤))) (n : ℕ) : GlobalTheory.EtC.Inv (l ^ n) (cech f) := by sorry
