-- Prove2me | Theorems.hex_8f.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_mem_frameStab_initCols_337895a941da
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_mem_frameStab_initCols_337895a941da
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:57:17.05191+00:00
-- url     : https://prove2.me/theorems/8f05bfab-2ab7-5605-89cf-f2970c8f5ed8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore mem frame Stab init Cols 337895a941da: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore mem frame Stab init Cols 337895a9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore mem frame Stab init Cols 337895a941da construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore mem frame Stab init Cols 337895a941da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviNormalizesUnipotentVariant.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviNormalizesUnipotentVariant.lean#L18-L29

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_mem_frameStab_initCols_337895a941da {C : Matrix (Fin n) (Fin r) E} {k : Fin r} {g : GAd σ J}
    (h : ∀ i : Fin r, i ≤ k → (matHom _ σ J g).1 *ᵥ (adMat F C)ᵀ i = (adMat F C)ᵀ i) :
    g ∈ frameStab σ J (initCols C k) ⊤ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«mem_frameStab_initCols» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_mem_frameStab_initCols_337895a941da
