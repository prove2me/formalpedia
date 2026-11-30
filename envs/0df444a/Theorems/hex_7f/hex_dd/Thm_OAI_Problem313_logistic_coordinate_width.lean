-- Prove2me | Theorems.hex_7f.hex_dd.Thm_OAI_Problem313_logistic_coordinate_width
-- name    : OAI.Problem313.logistic_coordinate_width
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:53:10.206398+00:00
-- url     : https://prove2.me/theorems/7fdd3176-bbc8-4368-bf0e-67c99d003261
-- title:
--   Integrating a logistic differential inequality
-- statement:
--   Let $a\le b$, $\mu$ continuous on $[a,b]$ with $0<\mu<1$ there, differentiable on $(a,b)$ with derivative $\mu'$, and
--   $$
--   \mu(x)(1-\mu(x))\le C\,\mu'(x)\qquad(a<x<b) .
--   $$
--   Then $b-a\le C\bigl(\mathrm{logit}\,\mu(b)-\mathrm{logit}\,\mu(a)\bigr)$, where $\mathrm{logit}(t)=\log t-\log(1-t)$.
--
--   With $\mu(p)$ the probability of a monotone event, Russo's formula $\mu'=I^p$, and $\mathrm{Var}=\mu(1-\mu)$, this converts a variance–influence inequality into a bound on the threshold width.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/ThresholdODE.lean#L21-L54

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
import Definitions.hex_99.hex_aa.Def_OAI_Combinatorics_SharpThreshold_ProjectionIdentities
import Definitions.hex_2f.hex_bd.Def_OAI_Combinatorics_SharpThreshold_FourierProjection
import Definitions.hex_64.hex_91.Def_OAI_Combinatorics_SharpThreshold_FourierOptionExpectation
import Definitions.hex_c7.hex_b4.Def_OAI_Combinatorics_SharpThreshold_Quantile

open OAI OAI.Problem313

theorem OAI.Problem313.logistic_coordinate_width {μ μ' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn μ (Set.Icc a b))
    (hμ : ∀ x ∈ Set.Icc a b, 0 < μ x ∧ μ x < 1)
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt μ (μ' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, μ x * (1 - μ x) ≤ C * μ' x) :
    b - a ≤ C * ((Real.log (μ b) - Real.log (1 - μ b)) -
      (Real.log (μ a) - Real.log (1 - μ a))) := by sorry
