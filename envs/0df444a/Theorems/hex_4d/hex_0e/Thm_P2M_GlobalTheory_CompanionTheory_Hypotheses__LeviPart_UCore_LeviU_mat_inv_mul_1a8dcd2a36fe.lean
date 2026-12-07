-- Prove2me | Theorems.hex_4d.hex_0e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mat_inv_mul_1a8dcd2a36fe
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mat_inv_mul_1a8dcd2a36fe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:04.406467+00:00
-- url     : https://prove2.me/theorems/4d0ee146-5158-558e-a598-a32924b53d3d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mat inv mul 1a8dcd2a36fe: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mat inv mul 1a8dcd2a36fe
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mat inv mul 1a8dcd2a36fe construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mat inv mul 1a8dcd2a36fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedAutomorphicInvariance.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedAutomorphicInvariance.lean#L72-L73

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_3f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedAutomorphicInvariance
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mat_inv_mul_1a8dcd2a36fe (g : GAd σ J) : (matHom _ σ J g⁻¹).1 * (matHom _ σ J g).1 = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«LeviU».«mat_inv_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mat_inv_mul_1a8dcd2a36fe
