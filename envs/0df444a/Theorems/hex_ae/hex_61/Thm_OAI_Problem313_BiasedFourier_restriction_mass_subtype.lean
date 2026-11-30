-- Prove2me | Theorems.hex_ae.hex_61.Thm_OAI_Problem313_BiasedFourier_restriction_mass_subtype
-- name    : OAI.Problem313.BiasedFourier.restriction_mass_subtype
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:25:19.830664+00:00
-- url     : https://prove2.me/theorems/ae610f1c-cdcd-4809-a2d9-40850f29e62f
-- title:
--   Average Fourier mass of restrictions
-- statement:
--   Let $\iota$ be finite, $0<p<1$, and let $\hat g(S)=\sum_xw_p(x)g(x)\chi_S(x)$ be the $p$-biased Fourier coefficients, where $\chi_S(x)=\prod_{i\in S}([x_i]-p)/\sqrt{p(1-p)}$. Let $P$ split $\iota$ into free and exterior coordinates, with restrictions $f_y$. For any function $L$ of free supports,
--   $$
--   \sum_yw_p(y)\sum_AL(A)\,\widehat{f_y}(A)^2=\sum_{S\subseteq\iota}L(S\cap\text{free})\,\hat f(S)^2 .
--   $$
--
--   On average over the exterior, the Fourier mass of the restriction at a free support $A$ equals the total mass of $f$ on supports whose free part is $A$. No condition is imposed on the exterior degree.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/RestrictionMassSubtype.lean#L104-L130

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
import Definitions.hex_c6.hex_06.Def_OAI_Combinatorics_SharpThreshold_BooleanDerivative
import Definitions.hex_2f.hex_91.Def_OAI_Combinatorics_SharpThreshold_RestrictionInfluence
import Definitions.hex_90.hex_c8.Def_OAI_Combinatorics_SharpThreshold_RestrictionMassSubtype

open OAI OAI.Problem313 OAI.Problem313.BiasedFourier
universe u
open scoped BigOperators
variable {ι : Type u} [Fintype ι] (P : ι → Prop) [DecidablePred P]

theorem OAI.Problem313.BiasedFourier.restriction_mass_subtype [DecidableEq ι] {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ)
    (L : Finset {i // P i} → ℝ) :
    (∑ y : {i // ¬P i} → Bool, weight p y *
      ∑ A : Finset {i // P i}, L A * coeff p (restrictCube P f y) A ^ 2) =
      ∑ S : Finset ι, L (S.subtype P) * coeff p f S ^ 2 := by sorry
