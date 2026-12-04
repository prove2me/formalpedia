-- Prove2me | Theorems.hex_c2.hex_fd.Thm_GlobalTheory_CompanionTheory_LatOKElem_fk_xi_pow
-- name    : GlobalTheory.CompanionTheory.LatOKElem.fk_xi_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:59.845704+00:00
-- url     : https://prove2.me/theorems/c2fd8b57-80a6-5a0f-9304-760c443a25c0
-- title:
--   Lat OKElem: fk xi pow
-- statement:
--   The Lat OKElem construction uses the fk xi pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L248-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L248-L257

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LatOKElem.fk_xi_pow (k : ℕ) : fk l k (xi0 l) ^ k = 0 := by sorry
