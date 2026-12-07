-- Prove2me | Theorems.hex_cf.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Down_adMat_mulVec_9f2decc610bc
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Down_adMat_mulVec_9f2decc610bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:03.397425+00:00
-- url     : https://prove2.me/theorems/cf9c3426-b98d-5a59-b9dd-c3106f94b30d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Down ad Mat mul Vec 9f2decc610bc: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Down ad Mat mul Vec 9f2dec
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Down ad Mat mul Vec 9f2decc610bc construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Down ad Mat mul Vec 9f2decc610bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviInfUnipotentLeHermitianPart.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviInfUnipotentLeHermitianPart.lean#L19-L21

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviInfUnipotentLeHermitianPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice.Down
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Down_adMat_mulVec_9f2decc610bc {a c : ℕ} (M : Matrix (Fin a) (Fin c) E) (v : Fin c → E) :
    adMat F M *ᵥ adV (F := F) v = adV (F := F) (M *ᵥ v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Slice».«Down».«adMat_mulVec» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Down_adMat_mulVec_9f2decc610bc
