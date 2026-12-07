-- Prove2me | Theorems.hex_ca.hex_4d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_sub_68e9bc9ec254
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_sub_68e9bc9ec254
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:26.095661+00:00
-- url     : https://prove2.me/theorems/ca4d6664-7a2e-55d9-a24d-8af9b006708a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T sub 68e9bc9ec254: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T sub 68e9bc9ec254
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T sub 68e9bc9ec254 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T sub 68e9bc9ec254 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L47-L49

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
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_sub_68e9bc9ec254 {s : R →+* R} {a b : Type} (M N : Matrix a b R) :
    Formalism.UG.cT s (M - N) = Formalism.UG.cT s M - Formalism.UG.cT s N := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«cT_sub» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_sub_68e9bc9ec254
