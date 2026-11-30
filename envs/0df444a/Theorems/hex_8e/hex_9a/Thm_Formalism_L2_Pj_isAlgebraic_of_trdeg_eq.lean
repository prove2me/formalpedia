-- Prove2me | Theorems.hex_8e.hex_9a.Thm_Formalism_L2_Pj_isAlgebraic_of_trdeg_eq
-- name    : Formalism.L2.Pj.isAlgebraic_of_trdeg_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:43:28.533742+00:00
-- url     : https://prove2.me/theorems/8e9a28f7-6812-54d6-b9b3-0d5574bfe4a8
-- title:
--   Pj: is Algebraic of trdeg eq
-- statement:
--   The Pj construction uses the is Algebraic of trdeg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IsAlgebraicOfTrdegEq.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IsAlgebraicOfTrdegEq.lean#L65-L73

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

theorem Formalism.L2.Pj.isAlgebraic_of_trdeg_eq (F : IntermediateField K L) (d : ℕ) (hF : Algebra.trdeg K F = d)
    (hL : Algebra.trdeg K L = d) : Algebra.IsAlgebraic F L := by sorry
