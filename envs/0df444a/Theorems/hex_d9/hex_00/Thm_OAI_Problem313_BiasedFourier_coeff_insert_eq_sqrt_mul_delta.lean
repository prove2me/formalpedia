-- Prove2me | Theorems.hex_d9.hex_00.Thm_OAI_Problem313_BiasedFourier_coeff_insert_eq_sqrt_mul_delta
-- name    : OAI.Problem313.BiasedFourier.coeff_insert_eq_sqrt_mul_delta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:06:11.082316+00:00
-- url     : https://prove2.me/theorems/d900edf1-4ae8-4465-b2a8-0a0e2ae802af
-- title:
--   Fourier coefficients of a discrete derivative
-- statement:
--   Let $\iota$ be finite, $0<p<1$, and use the $p$-biased Fourier coefficients $\hat g(S)$. For $g:\{0,1\}^\iota\to\mathbb{R}$, a coordinate $i$ and $A\subseteq\iota$ with $i\notin A$,
--   $$
--   \hat g(A\cup\{i\})=\sqrt{p(1-p)}\ \widehat{\Delta_ig}(A),\qquad\Delta_ig(x)=g(x^{i\to1})-g(x^{i\to0}) .
--   $$
--
--   The derivative in direction $i$ shifts the Fourier support down by $i$ and scales by the standard deviation of a biased bit. This gives the Fourier formula for influences.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/FourierDerivative.lean#L67-L108

import Mathlib
import Definitions.hex_ac.hex_bd.Def_SharpThreshold
import Definitions.hex_ca.hex_48.Def_OAI_Combinatorics_SharpThreshold_Model
import Definitions.hex_08.hex_71.Def_OAI_Combinatorics_SharpThreshold_BlockOrbit
import Definitions.hex_8c.hex_7f.Def_OAI_Combinatorics_SharpThreshold_FourierBasis
import Definitions.hex_bc.hex_22.Def_OAI_Combinatorics_SharpThreshold_FourierOrthogonality
import Definitions.hex_b4.hex_c2.Def_OAI_Combinatorics_SharpThreshold_FourierOption
import Definitions.hex_71.hex_14.Def_OAI_Combinatorics_SharpThreshold_SupportDegree
import Definitions.hex_24.hex_61.Def_OAI_Combinatorics_SharpThreshold_BlockCounting
import Definitions.hex_35.hex_8d.Def_OAI_Combinatorics_SharpThreshold_GraphBlockCapture
import Definitions.hex_2e.hex_84.Def_OAI_Combinatorics_SharpThreshold_Permutation
import Definitions.hex_72.hex_de.Def_OAI_Combinatorics_SharpThreshold_InfluenceReindex
import Definitions.hex_72.hex_5e.Def_OAI_Combinatorics_SharpThreshold_BlockRestrictionSymmetry
import Definitions.hex_5e.hex_e9.Def_OAI_Combinatorics_SharpThreshold_BlockSymmetry
import Definitions.hex_7f.hex_d6.Def_OAI_Combinatorics_SharpThreshold_BlockOrbits
import Definitions.hex_bb.hex_29.Def_OAI_Combinatorics_SharpThreshold_Probability
import Definitions.hex_bc.hex_b0.Def_OAI_Combinatorics_SharpThreshold_FourierVariance
import Definitions.hex_df.hex_d9.Def_OAI_Combinatorics_SharpThreshold_RussoReindex
import Definitions.hex_fa.hex_93.Def_OAI_Combinatorics_SharpThreshold_FourierDerivative

open OAI OAI.Problem313 OAI.Problem313.BiasedFourier
universe u
open scoped BigOperators
variable {ι : Type u} [DecidableEq ι]
variable [Fintype ι]

theorem OAI.Problem313.BiasedFourier.coeff_insert_eq_sqrt_mul_delta {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (g : (ι → Bool) → ℝ) (i : ι) (A : Finset ι) (hi : i ∉ A) :
    coeff p g (insert i A) =
      Real.sqrt (p * (1-p)) * coeff p (delta i g) A := by sorry
