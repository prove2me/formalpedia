-- Prove2me | Theorems.hex_92.hex_68.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_commute_of_proj_d06d098e2c6f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_commute_of_proj_d06d098e2c6f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:02.941362+00:00
-- url     : https://prove2.me/theorems/9268bc41-ac19-5805-b954-cb0af4d844af
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm commute of proj d06d098e2c6f: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm commute of proj d06d098e2c6f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm commute of proj d06d098e2c6f construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm commute of proj d06d098e2c6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L17-L29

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_commute_of_proj_d06d098e2c6f {x y P Q : Matrix m m R} (hPQ : P + Q = 1) (hxP : x * P = P * x) (hxQ : x * Q = Q)
    (hyP : y * P = P) (hyQ : y * Q = Q * y) : x * y = y * x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«commute_of_proj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_commute_of_proj_d06d098e2c6f
