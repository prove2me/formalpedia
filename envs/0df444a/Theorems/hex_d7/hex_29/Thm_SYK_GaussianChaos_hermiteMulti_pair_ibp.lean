-- Prove2me | Theorems.hex_d7.hex_29.Thm_SYK_GaussianChaos_hermiteMulti_pair_ibp
-- name    : SYK.GaussianChaos.hermiteMulti_pair_ibp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:01.83733+00:00
-- url     : https://prove2.me/theorems/d729e948-2040-52de-92ff-4879af33c2bb
-- title:
--   Gaussian Chaos: hermite Multi pair ibp
-- statement:
--   Integration by parts for the pairing of two multivariate Hermite
--   functions. Their polynomial structure supplies all growth hypotheses.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L872-L894
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L872-L894

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.hermiteMulti_pair_ibp (α β : ι → ℕ) :
    (∫ g, hermiteMulti α g * hermiteMulti β g
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, partialMulti α (hermiteMulti β) g
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry
