-- Prove2me | Theorems.hex_ae.hex_cd.Thm_GlobalTheory_CompanionTheory_TensContr_contr_add
-- name    : GlobalTheory.CompanionTheory.TensContr.contr_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:29:33.183447+00:00
-- url     : https://prove2.me/theorems/aecda41e-bb8c-5b9d-a6fe-8bae169662d4
-- title:
--   Tens Contr: contr add
-- statement:
--   The Tens Contr construction uses the contr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigen.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigen.lean#L35-L37

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_ec.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensContr
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensContr.contr_add (s t : V ⊗[ℂ] W) (l : Module.Dual ℂ W) :
    contr (s + t) l = contr s l + contr t l := by sorry
