-- Prove2me | Theorems.hex_cf.hex_76.Thm_GlobalTheory_CompanionTheory_LatOKElem_theta_eval
-- name    : GlobalTheory.CompanionTheory.LatOKElem.theta_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:46.184036+00:00
-- url     : https://prove2.me/theorems/cf76b934-4aff-5c1d-8dda-2c472c775926
-- title:
--   Lat OKElem: theta eval
-- statement:
--   The Lat OKElem construction uses the theta eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L166-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L166-L180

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

theorem GlobalTheory.CompanionTheory.LatOKElem.theta_eval (E₀ : ℤ_[l][X]) (a : Ainf l) (xa : PadicAlgCl l)
    (ha : ((theta0 l a : OC l) : ℂ_[l]) = (xa : ℂ_[l])) :
    ((theta0 l ((E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).eval a) : OC l) : ℂ_[l]) =
      ((aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))) : PadicAlgCl l) : ℂ_[l]) := by sorry
