-- Prove2me | Theorems.hex_88.hex_d0.Thm_GlobalTheory_CompanionTheory_RealHCLv_evalPair_toE_eq_evalKPair
-- name    : GlobalTheory.CompanionTheory.RealHCLv.evalPair_toE_eq_evalKPair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:17:54.682636+00:00
-- url     : https://prove2.me/theorems/88d0bd5d-4faa-56d7-93af-8218ad4bf01e
-- title:
--   Real HCLv: eval Pair to E eq eval KPair
-- statement:
--   The Real HCLv construction uses the eval Pair to E eq eval KPair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L226-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L226-L232

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Definitions.hex_a2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdFamL
import Definitions.hex_cb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDecompositionLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealHCLv
open PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RealHCLv.evalPair_toE_eq_evalKPair (E1 E2 : Fin n → Fin n → Module.End ℂ V) (a : FA n) :
    GlobalTheory.CompanionTheory.PairMult.ev2 E1 E2 (toE a) = evKP E1 E2 a := by sorry
