-- Prove2me | Theorems.hex_95.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_block_disjoint_8ed957b6f42d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_block_disjoint_8ed957b6f42d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:27.988064+00:00
-- url     : https://prove2.me/theorems/953739c4-7476-51b9-a14d-ce884715fac8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block disjoint 8ed957b6f42d: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block disjoint 8ed957b6f42d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block disjoint 8ed957b6f42d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm block disjoint 8ed957b6f42d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L201-L206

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
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_block_disjoint_8ed957b6f42d {T : Finset (Fin r)} {k k' : Fin r} (hk : k ∈ T) (hk' : k' ∈ T) (hne : k ≠ k') :
    Disjoint (block T k) (block T k') := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«block_disjoint» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_block_disjoint_8ed957b6f42d
