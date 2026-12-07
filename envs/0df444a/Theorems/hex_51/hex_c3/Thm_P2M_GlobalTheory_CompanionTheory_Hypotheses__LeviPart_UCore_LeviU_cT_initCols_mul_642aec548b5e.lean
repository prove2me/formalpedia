-- Prove2me | Theorems.hex_51.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_cT_initCols_mul_642aec548b5e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_cT_initCols_mul_642aec548b5e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:41:38.235789+00:00
-- url     : https://prove2.me/theorems/51c32ef8-8c8d-5b3a-8cca-ae43451f2f69
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U c T init Cols mul 642aec548b5e: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U c T init Cols mul 642aec54
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U c T init Cols mul 642aec548b5e construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U c T init Cols mul 642aec548b5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedAutomorphicInvariance.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedAutomorphicInvariance.lean#L79-L84

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_3f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedAutomorphicInvariance
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.LeviU
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_cT_initCols_mul_642aec548b5e (C : Matrix (Fin n) (Fin r) E) (k : Fin r) :
    cT (sigR (AF F) σ) (adMat F (initCols C k)) * adMat F J =
      (adMat F (cT (σ : E →+* E) C * J)).submatrix (Fin.castLE k.2) id := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«LeviU».«cT_initCols_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_cT_initCols_mul_642aec548b5e
