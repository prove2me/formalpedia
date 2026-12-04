-- Prove2me | Theorems.hex_6d.hex_6f.Thm_GlobalTheory_CompanionTheory_LatOKElem_bdr_eval
-- name    : GlobalTheory.CompanionTheory.LatOKElem.bdr_eval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:22:00.430356+00:00
-- url     : https://prove2.me/theorems/6d6fe9b7-9f16-58e3-9a47-1c246d4ba118
-- title:
--   Lat OKElem: bdr eval
-- statement:
--   The Lat OKElem construction uses the bdr eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L182-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L182-L190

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

theorem GlobalTheory.CompanionTheory.LatOKElem.bdr_eval (E₀ : ℤ_[l][X]) (xa : PadicAlgCl l) :
    ((E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).map
      (wittToBDeRhamPlus (normInteger ℂ_[l]) l)).eval (algClToBdR l xa) =
      algClToBdR l (aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l)))) := by sorry
