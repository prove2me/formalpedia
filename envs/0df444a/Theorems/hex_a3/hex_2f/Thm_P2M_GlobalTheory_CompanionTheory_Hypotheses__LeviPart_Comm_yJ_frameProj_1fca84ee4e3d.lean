-- Prove2me | Theorems.hex_a3.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_yJ_frameProj_1fca84ee4e3d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_yJ_frameProj_1fca84ee4e3d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:50.059494+00:00
-- url     : https://prove2.me/theorems/a32fa559-387b-56ed-865d-31d0ff2270fa
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm y J frame Proj 1fca84ee4e3d: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm y J frame Proj 1fca84ee4e3d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm y J frame Proj 1fca84ee4e3d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm y J frame Proj 1fca84ee4e3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L116-L120

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable (X Y : Matrix (Fin n) (Fin r) E)
variable {σ J X Y}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_yJ_frameProj_1fca84ee4e3d (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (B : Set (Fin r)) :
    Formalism.UG.cT (σ : E →+* E) Y * J * frameProj σ J X Y B = _root_.GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm.blockDiag B * (Formalism.UG.cT (σ : E →+* E) Y * J) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«yJ_frameProj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_yJ_frameProj_1fca84ee4e3d
