-- Prove2me | Theorems.hex_a1.hex_55.Thm_GlobalTheory_CompanionTheory_OneResProof_isB_of
-- name    : GlobalTheory.CompanionTheory.OneResProof.isB_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:57:03.448469+00:00
-- url     : https://prove2.me/theorems/a155e498-4f31-5ae9-907d-bcc578e35df1
-- title:
--   One Res Proof: is B of
-- statement:
--   The One Res Proof construction uses the is B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneResOfOneLow.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneResOfOneLow.lean#L91-L96

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneResOfOneLow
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
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneResProof
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.OneResProof.isB_of (A : Sy.{w} R ι) (p q : ℕ) (y : (dcx A).X p q) (h : ∀ i, y i ∈ (A.K (ent i)).B q) : IsB (dcx A) p q y := by sorry
