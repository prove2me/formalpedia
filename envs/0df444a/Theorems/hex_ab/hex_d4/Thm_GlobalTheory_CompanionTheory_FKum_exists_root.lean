-- Prove2me | Theorems.hex_ab.hex_d4.Thm_GlobalTheory_CompanionTheory_FKum_exists_root
-- name    : GlobalTheory.CompanionTheory.FKum.exists_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:40.670155+00:00
-- url     : https://prove2.me/theorems/abd4aa6d-22a9-576e-ad37-58573245b40e
-- title:
--   FKum: exists root
-- statement:
--   The FKum construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L48-L61

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FKum.exists_root (A : PAlg l) (n : ℕ) (w : (A.A)ˣ) : ∃ ω : (A.A)ˣ, ω ^ l ^ n = w := by sorry
