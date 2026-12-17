-- Prove2me | Theorems.hex_7c.hex_ca.Thm_Young_Hybrid_tsum_pairCoef
-- name    : Young.Hybrid.tsum_pairCoef
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:41.768973+00:00
-- url     : https://prove2.me/theorems/7cca7c58-a1ed-5a4b-ac56-e1a6b8aa902a
-- title:
--   The double Dirichlet series of pairCoef is L(s - iu, chi) L(s + iu, chi^-1)
-- statement:
--   The double Dirichlet series of $pairCoef$ is $L(s - iu, \chi ) L(s + iu, \chi ^{-1})$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `FEPair`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/FEPair.lean#L56-L81

import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.tsum_pairCoef {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    ∑' i : ℕ × ℕ, pairCoef χ u i *
        (((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) : ℝ)) : ℂ) ^ (-s) =
      χ.LFunction (s - (u : ℂ) * I) * χ⁻¹.LFunction (s + (u : ℂ) * I) := by sorry
