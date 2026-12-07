-- Prove2me | Theorems.hex_7f.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mul_eq_self_of_pair_74908d7549cd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mul_eq_self_of_pair_74908d7549cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:57.818472+00:00
-- url     : https://prove2.me/theorems/7f2b1011-6a57-5fb5-bd5a-f5ef71766a4b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mul eq self of pair 74908d7549cd: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mul eq self of pair 7490
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mul eq self of pair 74908d7549cd construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Levi U mul eq self of pair 74908d7549cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedAutomorphicInvariance.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedAutomorphicInvariance.lean#L55-L63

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
variable {R : Type} [CommRing R] {a b : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mul_eq_self_of_pair_74908d7549cd (s : R →+* R) {G A : Matrix (Fin a) (Fin a) R} {C D : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin b) R} (hU : cT s G * A * G = A) (hCD : cT s C * A * D = 1) (hGC : G * C = C)
    (hGD : G * D = D * B) : G * D = D := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«LeviU».«mul_eq_self_of_pair» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_LeviU_mul_eq_self_of_pair_74908d7549cd
