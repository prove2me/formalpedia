-- Prove2me | Theorems.hex_4e.hex_38.Thm_GlobalTheory_CompanionTheory_LevChainRel_adLL_eq
-- name    : GlobalTheory.CompanionTheory.LevChainRel.adLL_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:18.352808+00:00
-- url     : https://prove2.me/theorems/4e386390-15f6-5d3c-a01a-f35c3a41b3eb
-- title:
--   Lev Chain Rel: ad LL eq
-- statement:
--   The Lev Chain Rel construction uses the ad LL eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L211-L215

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.adLL_eq (lev : Fin n → ℕ) (s : Bool) (p q : Fin n) :
    (adLL lev s p q : Module.End ℂ (Cq n V)) =
      quadA (fun k l => (creL k * annL l : Module.End ℂ (Cq n V))) (Mx lev s p q) := by sorry
