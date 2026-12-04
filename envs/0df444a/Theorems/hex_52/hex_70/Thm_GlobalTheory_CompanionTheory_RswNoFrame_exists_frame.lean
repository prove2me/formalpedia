-- Prove2me | Theorems.hex_52.hex_70.Thm_GlobalTheory_CompanionTheory_RswNoFrame_exists_frame
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.exists_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:33:30.58822+00:00
-- url     : https://prove2.me/theorems/527015f4-dc14-5ccd-b9a7-4de91b8e45eb
-- title:
--   Rsw No Frame: exists frame
-- statement:
--   The Rsw No Frame construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L77-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L77-L147

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {R : Type*} [CommRing R] (c : R →+* R)
variable {c}

theorem GlobalTheory.CompanionTheory.RswNoFrame.exists_frame (hc : ∀ x, c (c x) = x) {N r t : ℕ} {G Gi : Matrix (Fin N) (Fin N) R}
    (hGi : G * Gi = 1) (hG : st c G = G) {b bi : Matrix (Fin r) (Fin r) R} (hbi : b * bi = 1)
    {x : Matrix (Fin N) (Fin r) R} {y : Matrix (Fin N) (Fin t) R} {L : Matrix (Fin t) (Fin N) R}
    (hLx : L * x = 0) (hLy : L * y = 1) (hx : st c x * G * x = b)
    (hq : st c y * G * y - st c (bi * (st c x * G * y)) * b * (bi * (st c x * G * y)) = 0)
    {half : R} (h2 : 2 * half = 1) :
    ∃ T : Matrix (Fin N) ((Fin t ⊕ Fin t) ⊕ Fin r) R, st c T * G * T = hsum t b := by sorry
