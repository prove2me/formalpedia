-- Prove2me | Theorems.hex_5e.hex_5d.Thm_OAI_Problem313_RestrictionInfluence_join_update
-- name    : OAI.Problem313.RestrictionInfluence.join_update
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:22:02.418803+00:00
-- url     : https://prove2.me/theorems/5e5d88f8-44f6-4cd6-9120-96cb2f2037eb
-- title:
--   Updating a free coordinate commutes with joining
-- statement:
--   Let $\iota$ be a finite set of coordinates and $P$ a predicate splitting it into free coordinates $\{i:P(i)\}$ and exterior coordinates $\{i:\neg P(i)\}$. For a free configuration $x$ and an exterior configuration $y$, $\mathrm{join}(x,y)$ is the full configuration. The $p$-biased weight is $w_p(x)=\prod_ip^{[x_i]}(1-p)^{1-[x_i]}$ on any coordinate set. For a free coordinate $i$ and a bit $b$,
--   $$
--   \mathrm{join}(x^{i\to b},y)=\mathrm{join}(x,y)^{i\to b} .
--   $$
--
--   Pivotality of a free coordinate for the restriction is the same as pivotality for the full function at the joined configuration.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/RestrictionInfluence.lean#L69-L84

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

open OAI OAI.Problem313 OAI.Problem313.RestrictionInfluence
universe u
open scoped BigOperators
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (P : ι → Prop) [DecidablePred P]

omit [Fintype ι] in
theorem OAI.Problem313.RestrictionInfluence.join_update (x : {i // P i} → Bool) (y : {i // ¬ P i} → Bool)
    (i : {i // P i}) (b : Bool) :
    join P (Function.update x i b) y = Function.update (join P x y) i.val b := by sorry
