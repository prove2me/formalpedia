-- Prove2me | Theorems.hex_c6.hex_13.Thm_GlobalTheory_CompanionTheory_EtSpecProof_glob_add
-- name    : GlobalTheory.CompanionTheory.EtSpecProof.glob_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:20.635002+00:00
-- url     : https://prove2.me/theorems/c6132d6c-2e75-5a39-810d-5d1d4cc34c77
-- title:
--   Et Spec Proof: glob add
-- statement:
--   The Et Spec Proof construction uses the glob add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EdgeUnique.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EdgeUnique.lean#L47-L50

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6f.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EdgeUnique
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtSpecProof
variable {q : ℕ} {C : Type 1} [Category.{0} C] {P : Probe C q} {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.EtSpecProof.glob_add (Y : P.Pts X) (i : ℤ) (j : ℕ) (a b : Sec ((GlobalTheory.EtC.res _ (tw q i)).X (j : ℤ)) X) :
    Y.glob i j (a + b) = Y.glob i j a + Y.glob i j b := by sorry
