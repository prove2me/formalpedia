-- Prove2me | Theorems.hex_c5.hex_bc.Thm_GlobalTheory_CompanionTheory_DiracK_dirac_sq_ring
-- name    : GlobalTheory.CompanionTheory.DiracK.dirac_sq_ring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:54.429241+00:00
-- url     : https://prove2.me/theorems/c5bc66ac-b8c0-5f28-a312-7ac6e26aab68
-- title:
--   Dirac K: dirac sq ring
-- statement:
--   The Dirac K construction uses the dirac sq ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L287-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L287-L388

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.DiracK.dirac_sq_ring (p k g : Fin n → Fin n → A)
    (hg : ∀ a b d e, g a b * g d e + g d e * g a b = if a = e ∧ b = d then (2 : ℂ) • (1 : A) else 0)
    (hp : ∀ a b c d, p a b * p c d - p c d * p a b = (if b = c then k a d else 0) - (if d = a then k c b else 0))
    (hpg : ∀ a b c d, p a b * g c d = g c d * p a b) :
    (∑ a, ∑ b, p a b * g b a) * (∑ a, ∑ b, p a b * g b a) =
      ∑ a, ∑ b, p a b * p b a -
        2 * ∑ a, ∑ d, k a d * ((1 / 2 : ℂ) • ∑ e, g d e * g e a - if d = a then ((n : ℂ) / 2) • (1 : A) else 0) := by sorry
