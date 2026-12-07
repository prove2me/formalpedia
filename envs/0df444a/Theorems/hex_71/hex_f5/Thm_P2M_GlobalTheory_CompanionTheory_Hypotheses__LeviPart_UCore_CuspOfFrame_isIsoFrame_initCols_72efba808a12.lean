-- Prove2me | Theorems.hex_71.hex_f5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isIsoFrame_initCols_72efba808a12
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isIsoFrame_initCols_72efba808a12
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:30:23.342083+00:00
-- url     : https://prove2.me/theorems/71f560b9-e236-5271-b72d-5ed72baf7088
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame is Iso Frame init Cols 72efba808a12: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame is Iso
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame is Iso Frame init Cols 72efba808a12 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame is Iso Frame init Cols 72efba808a12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedCuspConstantTermVanish.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedCuspConstantTermVanish.lean#L14-L23

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_6b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentOfIsWittFrame
import Definitions.hex_6c.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedCuspConstantTermVanish
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.CuspOfFrame

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isIsoFrame_initCols_72efba808a12 {D : D7} {V : HSp D} {m : ℕ} {X Y : Matrix (Fin V.rank) (Fin m) D.host.E}
    (hW : IsWittFrame D.sp.cm.sig V.gram X Y) (k : Fin m) : IsIsoFrame V (GlobalTheory.StdPar.initCols X k) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«CuspOfFrame».«isIsoFrame_initCols» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isIsoFrame_initCols_72efba808a12
