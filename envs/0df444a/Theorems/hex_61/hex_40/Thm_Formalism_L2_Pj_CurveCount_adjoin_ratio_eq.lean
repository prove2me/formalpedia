-- Prove2me | Theorems.hex_61.hex_40.Thm_Formalism_L2_Pj_CurveCount_adjoin_ratio_eq
-- name    : Formalism.L2.Pj.CurveCount.adjoin_ratio_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:43:14.940904+00:00
-- url     : https://prove2.me/theorems/61403b59-06e0-5dfb-ab1a-6559fa819616
-- title:
--   Curve Count: adjoin ratio eq
-- statement:
--   The Curve Count construction uses the adjoin ratio eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveCountB.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveCountB.lean#L44-L56

import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_8b.hex_76.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountB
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor MvPolynomial
open Formalism.L2.Pj.CurveCount
variable {K : Type*} [Field K] {N : ℕ}

theorem Formalism.L2.Pj.CurveCount.adjoin_ratio_eq {L : Type*} [Field L] [Algebra K L] (v : Fin N → L) {a b : Fin N} (ha : v a ≠ 0)
    (hb : v b ≠ 0) :
    IntermediateField.adjoin K (Set.range fun i => v i / v a) = IntermediateField.adjoin K (Set.range fun i => v i / v b) := by sorry
