-- Prove2me | Theorems.hex_bb.hex_54.Thm_Formalism_L2_Pj_homQ_of_mem_adjoin
-- name    : Formalism.L2.Pj.homQ_of_mem_adjoin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:43:22.770835+00:00
-- url     : https://prove2.me/theorems/bb54566f-db23-5a30-ac51-0ed66ccd3188
-- title:
--   Pj: hom Q of mem adjoin
-- statement:
--   The Pj construction uses the hom Q of mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IsAlgebraicOfTrdegEq.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IsAlgebraicOfTrdegEq.lean#L57-L63

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_d9.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInstSt
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_41.hex_cc.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsAlgebraicOfTrdegEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {N : ℕ}

theorem Formalism.L2.Pj.homQ_of_mem_adjoin (x : Fin N → L) (k₀ : Fin N) (hx : x k₀ ≠ 0) {f : L}
    (hf : f ∈ IntermediateField.adjoin K (Set.range fun m => x m / x k₀)) : HomQ K x f := by sorry
