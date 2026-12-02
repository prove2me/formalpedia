-- Prove2me | Theorems.hex_cb.hex_d9.Thm_GlobalTheory_CompanionTheory_EpsRootProof_sharp_s_eq_oC_untilt
-- name    : GlobalTheory.CompanionTheory.EpsRootProof.sharp_s_eq_oC_untilt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:43.097533+00:00
-- url     : https://prove2.me/theorems/cbd919dc-0087-511f-aae5-347f86933cb3
-- title:
--   Eps Root Proof: sharp s eq o C untilt
-- statement:
--   The Eps Root Proof construction uses the sharp s eq o C untilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UntiltIterateSymmEpsilon.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UntiltIterateSymmEpsilon.lean#L34-L39

import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_cd.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltIterateSymmEpsilon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsRootProof
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.CompanionTheory.EpsRootProof.sharp_s_eq_oC_untilt (A : PAlg l) (x : Ob l) : A.sharp (A.s x) = A.oC (PreTilt.untilt x) := by sorry
