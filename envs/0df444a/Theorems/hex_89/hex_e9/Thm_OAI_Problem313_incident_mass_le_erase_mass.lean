-- Prove2me | Theorems.hex_89.hex_e9.Thm_OAI_Problem313_incident_mass_le_erase_mass
-- name    : OAI.Problem313.incident_mass_le_erase_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:33:43.239123+00:00
-- url     : https://prove2.me/theorems/89e9da2e-17cd-4515-86e4-d3736de032b5
-- title:
--   Supports through a coordinate inject into derivative supports
-- statement:
--   Let $\iota$ be finite, $i\in\iota$, $b\ge0$ on subsets, $C\ge0$, and suppose $a_S=C\,b_{S\setminus\{i\}}$ whenever $i\in S$. Then for every $k$,
--   $$
--   \sum_{S\ni i,\ |S|\le k}a_S\le C\sum_{|T|\le k}b_T .
--   $$
--
--   With $a$ the squared Fourier coefficients of $f$ and $b$ those of $\Delta_if$, this bounds the mass through $i$ by the low-level mass of the derivative.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/LowDegreeBounds.lean#L73-L111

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

open OAI OAI.Problem313
universe u
open Finset

theorem OAI.Problem313.incident_mass_le_erase_mass
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a b : Finset ι → ℝ) (hb : ∀ T, 0 ≤ b T) (i : ι) (k C : ℝ)
    (hC : 0 ≤ C)
    (hderiv : ∀ S, i ∈ S → a S = C * b (S.erase i)) :
    (∑ S : Finset ι, if i ∈ S ∧ (S.card : ℝ) ≤ k then a S else 0) ≤
      C * ∑ T : Finset ι, if (T.card : ℝ) ≤ k then b T else 0 := by sorry
