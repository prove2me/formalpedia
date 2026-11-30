-- Prove2me | Theorems.hex_5d.hex_b6.Thm_OAI_FiniteCircle_exists_power_parameters
-- name    : OAI.FiniteCircle.exists_power_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T14:30:22.258014+00:00
-- url     : https://prove2.me/theorems/5db69520-e2ee-4a94-9119-b82cf4324ad6
-- title:
--   Parameters $b\ge 2$, $H\ge 1$ with $d\le b^H$ and $4b\,(1024(\lfloor\log_2 b^H\rfloor+1)^2)^H\le e^{32\sqrt{\ln d\,\ln\ln d}}$
-- statement:
--   Let $d$ be a natural number with $\ln d\ge 16$, where $\ln$ is the natural logarithm (equivalently, $d\ge e^{16}$). Then there exist natural numbers $b\ge 2$ and $H\ge 1$ such that $d\le b^H$ and
--   $$4b\,\Bigl(1024\bigl(\lfloor\log_2(b^H)\rfloor+1\bigr)^2\Bigr)^{H}\le\exp\Bigl(32\sqrt{\ln d\cdot\ln\ln d}\Bigr).$$
--
--   This is the parameter choice behind an $\exp\bigl(O(\sqrt{\log d\,\log\log d})\bigr)$ upper bound for embedding edit distance into $\ell^1$. Words of length at most $d$ are padded to the common length $b^H$ and embedded by $H$ rounds of a lifting step, each of which multiplies the distortion by at most $1024(\lfloor\log_2 b^H\rfloor+1)^2$, starting from a factor of order $b$. The lemma shows that the branching factor $b$ and the depth $H$ can be balanced so that the accumulated distortion (with an extra factor $4$ to spare) stays below $\exp\bigl(32\sqrt{\ln d\,\ln\ln d}\bigr)$.
--
--   **Formalization Note** $\lfloor\log_2(b^H)\rfloor$ is `Nat.log 2 (b^H)`, the logarithms are `Real.log`, the square root is `Real.sqrt`, and $d$ is cast from $\mathbb{N}$ to $\mathbb{R}$; under the hypothesis $\ln d\ge 16$ all logarithms involved are positive, so no junk-value conventions are used.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/FiniteCircle/UpperParameters.lean#L48-L166

import Mathlib
import Definitions.hex_c0.hex_a4.Def_FiniteCircle
import Definitions.hex_ae.hex_e6.Def_OAI_Combinatorics_FiniteCircle_Model
import Definitions.hex_ce.hex_52.Def_OAI_Combinatorics_FiniteCircle_Edit
import Definitions.hex_ba.hex_f7.Def_OAI_Combinatorics_FiniteCircle_Matching
import Definitions.hex_5c.hex_96.Def_OAI_Combinatorics_FiniteCircle_TaggedRows
import Definitions.hex_bf.hex_f6.Def_OAI_Combinatorics_FiniteCircle_PhaseCost
import Definitions.hex_ca.hex_67.Def_OAI_Combinatorics_FiniteCircle_CircleWords
import Definitions.hex_7f.hex_5b.Def_OAI_Combinatorics_FiniteCircle_MaskSeparation
import Definitions.hex_f0.hex_19.Def_OAI_Combinatorics_FiniteCircle_ExcludedSeparation
import Definitions.hex_b2.hex_c8.Def_OAI_Combinatorics_FiniteCircle_MaskDescent
import Definitions.hex_46.hex_6e.Def_OAI_Combinatorics_FiniteCircle_ExcludedDescent
import Definitions.hex_ea.hex_65.Def_OAI_Combinatorics_FiniteCircle_Primes
import Definitions.hex_59.hex_35.Def_OAI_Combinatorics_FiniteCircle_Fourier
import Definitions.hex_ea.hex_c7.Def_OAI_Combinatorics_FiniteCircle_DyadicShifts
import Definitions.hex_71.hex_e6.Def_OAI_Combinatorics_FiniteCircle_MaskBranching
import Definitions.hex_fb.hex_b7.Def_OAI_Combinatorics_FiniteCircle_TreeBranching
import Definitions.hex_75.hex_a7.Def_OAI_Combinatorics_FiniteCircle_Translations
import Definitions.hex_7b.hex_d8.Def_OAI_Combinatorics_FiniteCircle_Distortion
import Definitions.hex_93.hex_d5.Def_OAI_Combinatorics_FiniteCircle_BlockMatching
import Definitions.hex_f2.hex_1d.Def_OAI_Combinatorics_FiniteCircle_OffsetRecovery
import Definitions.hex_e3.hex_8d.Def_OAI_Combinatorics_FiniteCircle_RandomCodes
import Definitions.hex_f0.hex_32.Def_OAI_Combinatorics_FiniteCircle_Codes
import Definitions.hex_21.hex_df.Def_OAI_Combinatorics_FiniteCircle_Lower
import Definitions.hex_57.hex_0c.Def_OAI_Combinatorics_FiniteCircle_Windows
import Definitions.hex_2a.hex_6a.Def_OAI_Combinatorics_FiniteCircle_Partitions
import Definitions.hex_6b.hex_14.Def_OAI_Combinatorics_FiniteCircle_Histograms
import Definitions.hex_df.hex_3e.Def_OAI_Combinatorics_FiniteCircle_Separation

open OAI OAI.FiniteCircle
open scoped BigOperators List
open scoped ComplexConjugate
open RCLike Module
open Classical

theorem OAI.FiniteCircle.exists_power_parameters {d : ℕ} (hd : 16 ≤ Real.log d) :
    ∃ b H : ℕ, 2 ≤ b ∧ 1 ≤ H ∧ d ≤ b^H ∧
      (4 * (b:ℝ) * (1024 * ((Nat.log 2 (b^H) : ℝ)+1)^2)^H) ≤
        Real.exp (32 * Real.sqrt (Real.log d * Real.log (Real.log d))) := by sorry
