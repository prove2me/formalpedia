-- Prove2me | Theorems.hex_bc.hex_fe.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_frameProj_selfAdj_e0b22aa43529
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_frameProj_selfAdj_e0b22aa43529
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:42.614393+00:00
-- url     : https://prove2.me/theorems/bcfe0a07-526e-597f-8bba-5bdeb3c71169
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm frame Proj self Adj e0b22aa43529: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm frame Proj self Adj e0b22aa43529
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm frame Proj self Adj e0b22aa43529 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm frame Proj self Adj e0b22aa43529 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L122-L128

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_frameProj_selfAdj_e0b22aa43529 (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (B : Set (Fin r)) :
    Formalism.UG.cT (σ : E →+* E) (frameProj σ J X Y B) * J = J * frameProj σ J X Y B := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«frameProj_selfAdj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_frameProj_selfAdj_e0b22aa43529
