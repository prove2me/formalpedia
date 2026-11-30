-- Prove2me | Theorems.hex_5c.hex_fb.Thm_GlobalTheory_CompanionTheory_TensEigSecond_contr_map
-- name    : GlobalTheory.CompanionTheory.TensEigSecond.contr_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:05.479863+00:00
-- url     : https://prove2.me/theorems/5cfbcb7d-f1aa-50e6-8b16-22baa5b06ed5
-- title:
--   Tens Eig Second: contr map
-- statement:
--   The Tens Eig Second construction uses the contr map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L27-L32

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_32.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensEigSecond
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensEigSecond.contr_map (A : Module.End ℂ V) (B : Module.End ℂ W) (v : V ⊗[ℂ] W) (l : Module.Dual ℂ V) :
    B (contr v (l ∘ₗ A)) = contr (TensorProduct.map A B v) l := by sorry
