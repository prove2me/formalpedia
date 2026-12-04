-- Prove2me | Theorems.hex_d3.hex_38.Thm_GlobalTheory_CompanionTheory_RealHCLv_Lm_apply
-- name    : GlobalTheory.CompanionTheory.RealHCLv.Lm_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:49:15.436427+00:00
-- url     : https://prove2.me/theorems/d338a1d2-e50a-5360-a901-1f7abfd97f74
-- title:
--   Real HCLv: Lm apply
-- statement:
--   The Real HCLv construction uses the Lm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L253-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L253-L257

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

theorem GlobalTheory.CompanionTheory.RealHCLv.Lm_apply (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (w : Lt n → V) :
    Lm lev E1 E2 w = ∑ l : Lt n, if inUU lev l then xL E1 E2 l (w l) else 0 := by sorry
