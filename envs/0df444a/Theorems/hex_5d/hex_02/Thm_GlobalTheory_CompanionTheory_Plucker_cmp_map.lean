-- Prove2me | Theorems.hex_5d.hex_02.Thm_GlobalTheory_CompanionTheory_Plucker_cmp_map
-- name    : GlobalTheory.CompanionTheory.Plucker.cmp_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:06:21.492033+00:00
-- url     : https://prove2.me/theorems/5d0258f5-b798-4651-a8a2-81806736f843
-- title:
--   Plucker: cmp map
-- statement:
--   The Plucker construction uses the cmp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceGroupOfBlockDet.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceGroupOfBlockDet.lean#L58-L62

import Definitions.hex_e3.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_ConvGrOf
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_33.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceGroupOfBlockDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Plucker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : Type} [Fintype m] [DecidableEq m]
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Plucker.cmp_map {S : Type} [CommRing S] (f : R →+* S) (M : Matrix ι ι R) :
    (cmp (M.map f) : Matrix (Sub ι m) (Sub ι m) S) = (cmp M).map f := by sorry
