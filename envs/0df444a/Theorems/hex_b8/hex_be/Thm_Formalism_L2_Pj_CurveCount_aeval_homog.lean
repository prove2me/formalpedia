-- Prove2me | Theorems.hex_b8.hex_be.Thm_Formalism_L2_Pj_CurveCount_aeval_homog
-- name    : Formalism.L2.Pj.CurveCount.aeval_homog
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:43:13.353998+00:00
-- url     : https://prove2.me/theorems/b8be6429-0c25-5191-bbf6-513d6d22f0fd
-- title:
--   Curve Count: aeval homog
-- statement:
--   The Curve Count construction uses the aeval homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveCountB.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveCountB.lean#L24-L42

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

theorem Formalism.L2.Pj.CurveCount.aeval_homog {L : Type*} [Field L] [Algebra K L] (a : Fin N) (Q : MvPolynomial (Fin N) K) (y : Fin N → L)
    (hy : y a ≠ 0) : aeval y (homog a Q) = y a ^ Q.totalDegree * aeval (fun i => y i / y a) Q := by sorry
