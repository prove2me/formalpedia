-- Prove2me | Theorems.hex_ab.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_sig_sig_e80afa6952e1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_sig_sig_e80afa6952e1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:46.167198+00:00
-- url     : https://prove2.me/theorems/ab8ae15a-5d95-51f8-8c73-a3ecfd35b346
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm sig sig e80afa6952e1: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm sig sig e80afa6952e1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm sig sig e80afa6952e1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm sig sig e80afa6952e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L58-L61

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_0e.hex_9e.Thm_Formalism_QuantumDeterminants_GBasic_sig_sig
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_PlaceIdem_sig_sig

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_sig_sig_e80afa6952e1 (hCM : IsCMExt F E σ) (x : E) : σ (σ x) = x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«sig_sig» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_sig_sig_e80afa6952e1
