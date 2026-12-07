-- Prove2me | Theorems.hex_9d.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_add_77d09a16e157
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_add_77d09a16e157
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:02.605754+00:00
-- url     : https://prove2.me/theorems/9dae40b2-9f7d-5e40-8b68-76a0c17213c8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T add 77d09a16e157: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T add 77d09a16e157
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T add 77d09a16e157 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T add 77d09a16e157 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L43-L45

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_add_77d09a16e157 {s : R →+* R} {a b : Type} (M N : Matrix a b R) :
    Formalism.UG.cT s (M + N) = Formalism.UG.cT s M + Formalism.UG.cT s N := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«cT_add» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_add_77d09a16e157
