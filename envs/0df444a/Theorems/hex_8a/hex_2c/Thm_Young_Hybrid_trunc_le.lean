-- Prove2me | Theorems.hex_8a.hex_2c.Thm_Young_Hybrid_trunc_le
-- name    : Young.Hybrid.trunc_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:30:25.869348+00:00
-- url     : https://prove2.me/theorems/8a2cfd21-51c9-5182-8807-4133324e6f6c
-- title:
--   S <= S_infinity - S_{<=Y}
-- statement:
--   **$S \le  S_\infty  - S_{\le Y}$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `STrunc`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/STrunc.lean#L82-L186

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_55.hex_fd.Def_Young_Hybrid_STrunc
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2c.hex_b4.Def_Young_Hybrid_Tail
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem Young.Hybrid.trunc_le (A : ℕ × ℕ → ℂ) {R : ℝ} (hA : ∀ p, ‖A p‖ ≤ R) {N Y : ℝ} (hN : 0 < N)
    (hY : Y < N / 2) (Pset : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ Pset, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ Y) :
    ∑ p ∈ pairs N, ‖A p‖ ^ 2 ≤ ∑' i, sInfTermA A N i -
      ∑ p ∈ Pset, ∑' j : ℕ, sInfTermA A N ((j + 1) * p.1 - 1, (j + 1) * p.2 - 1) := by sorry
