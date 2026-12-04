-- Prove2me | Theorems.hex_95.hex_34.Thm_GlobalTheory_CompanionTheory_LatOKElem_root_unique
-- name    : GlobalTheory.CompanionTheory.LatOKElem.root_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:06.118808+00:00
-- url     : https://prove2.me/theorems/95347095-18de-54a1-8e0e-5c95cd6cf281
-- title:
--   Lat OKElem: root unique
-- statement:
--   The Lat OKElem construction uses the root unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L47-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L47-L66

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
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.LatOKElem.root_unique (E : R[X]) (a α β : R) (hα : E.eval α = 0) (hβ : E.eval β = 0)
    (hu : IsUnit (E.derivative.eval a)) (hαa : IsNilpotent (α - a)) (hβa : IsNilpotent (β - a)) :
    α = β := by sorry
