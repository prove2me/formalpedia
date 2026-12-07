-- Prove2me | Theorems.hex_8b.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_mem_unip_of_mat_3795d606552f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_mem_unip_of_mat_3795d606552f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:01.520479+00:00
-- url     : https://prove2.me/theorems/8b7a637f-e973-5cbc-9fe2-e1f7922ad0a5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice mem unip of mat 3795d606552f: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice mem unip of mat 3795d606552f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice mem unip of mat 3795d606552f construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice mem unip of mat 3795d606552f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedConstantTermCompatible.lean#L36-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedConstantTermCompatible.lean#L36-L135

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedConstantTermCompatible
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n n' : ℕ} (J : Matrix (Fin n) (Fin n) E) (J' : Matrix (Fin n') (Fin n') E) {m m' : ℕ}
omit [NumberField E]
variable {σ J J'}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_mem_unip_of_mat_3795d606552f {T : Finset (Fin m)} {X : Matrix (Fin n) (Fin m) E} {X' : Matrix (Fin n') (Fin m') E}
    {I : Matrix (Fin n) (Fin n') E} {P : Matrix (Fin n') (Fin n) E} {e : Fin m' → Fin m}
    (he : StrictMono e) (hr : ∀ i, i ∉ upTo T ↔ i ∈ Set.range e)
    (hIX : I * X' = X.submatrix id e) (hPX : P * X.submatrix id e = X')
    (hPT : ∀ l ∈ upTo T, ∀ i, (P * X) i l = 0)
    (hG : Formalism.UG.cT (σ : E →+* E) I * J = J' * P)
    {g : GAd σ J} {b : GAd σ J'}
    (hg : (matHom _ σ J g).1 = 1 + adMat F I * ((matHom _ σ J' b).1 - 1) * adMat F P)
    {k : Fin m'} (hb : b ∈ unip σ J' X' {k}) : g ∈ unip σ J X (insert (e k) T) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Slice».«mem_unip_of_mat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_mem_unip_of_mat_3795d606552f
