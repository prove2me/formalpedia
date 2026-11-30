-- Prove2me | Theorems.hex_65.hex_13.Thm_OAI_MainGap_scalarCuntzLE_of_mem_Her
-- name    : OAI.MainGap.scalarCuntzLE_of_mem_Her
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T10:51:21.759632+00:00
-- url     : https://prove2.me/theorems/6513afc9-c717-4420-92fe-e74acdc8bb3a
-- title:
--   Positive elements of the hereditary subalgebra of $v$ are Cuntz-below $v$
-- statement:
--   Let $A$ be a C*-algebra, not necessarily unital, with its usual order. For $v\in A$ let $\operatorname{Her}(v)=\overline{\{\,v\,b\,v^*:\ b\in A\,\}}$, and for $u,v\in A$ write $u\precsim v$ if $u\in\overline{\{\,w^*\,v\,w:\ w\in A\,\}}$. Let $u,v\in A$ with $u\ge0$ and $v\ge0$. Then
--   $$u\in\operatorname{Her}(v)\ \Longrightarrow\ u\precsim v.$$
--
--   This is the basic source of Cuntz comparisons: membership in the hereditary subalgebra of $v$ implies domination by $v$. Combined with the fact that $0\le u\le v$ implies $u\in\operatorname{Her}(v)$, it shows that order domination implies Cuntz domination, and it also gives $Kv\precsim v$ for every $K>0$.
--
--   **Formalization Note** The relation is `ScalarCuntzLE u v`, $\operatorname{Her}(v)$ is `Her v`, and the order is `CStarAlgebra.spectralOrder`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CStarAlgebra/PureInfiniteness/IdealDetection.lean#L157-L178

import Mathlib
import Definitions.hex_6f.hex_b9.Def_IndividualStrongInfiniteness
import Definitions.hex_82.hex_95.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_ClosedIdeal
import Definitions.hex_7a.hex_ea.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_PositiveFunctional
import Definitions.hex_ae.hex_e3.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Representation
import Definitions.hex_c9.hex_7a.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Hereditary
import Definitions.hex_3a.hex_57.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Comparison
import Definitions.hex_92.hex_2e.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_OrthogonalSlots
import Definitions.hex_f8.hex_9c.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Cutoffs
import Definitions.hex_ce.hex_2a.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_ChoicePairs
import Definitions.hex_69.hex_cb.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_FourChoices
import Definitions.hex_83.hex_4b.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Defect
import Definitions.hex_7f.hex_c5.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Ultrafilter
import Definitions.hex_08.hex_3e.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Avoidance
import Definitions.hex_5a.hex_db.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Graph
import Definitions.hex_6c.hex_25.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Nonvanishing
import Definitions.hex_5f.hex_be.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Compression
import Definitions.hex_c6.hex_fa.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Shrinking
import Definitions.hex_2f.hex_3d.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Products
import Definitions.hex_70.hex_97.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_Separation
import Definitions.hex_c6.hex_11.Def_OAI_Analysis_CStarAlgebra_PureInfiniteness_IdealDetection

open OAI OAI.MainGap
open Filter
open scoped Topology CStarAlgebra ComplexOrder InnerProductSpace
attribute [local instance] OAI.MainGap.idealDetectionOrder
attribute [local instance] OAI.MainGap.idealDetectionStarOrder
variable {A : Type*} [NonUnitalCStarAlgebra A]

theorem OAI.MainGap.scalarCuntzLE_of_mem_Her {u v : A} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ∈ Her v) : ScalarCuntzLE u v := by sorry
