-- Prove2me | Theorems.hex_98.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_taylorLogMetric_U1_eq_U1
-- name    : Formalism.L2.GlobalTheoryTheory.taylorLogMetric_U1_eq_U1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:13:46.328566+00:00
-- url     : https://prove2.me/theorems/98503b67-e1e2-4c51-a58b-d49b01937f8c
-- title:
--   Global Theory Theory: taylor Log Metric U1 eq U1
-- statement:
--   The Global Theory Theory construction uses the taylor Log Metric U1 eq U1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L14-L18

import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions NumberField

theorem Formalism.L2.GlobalTheoryTheory.taylorLogMetric_U1_eq_U1 (Λ : AddSubgroup ℂ) (x : ℂ) (G : ℂ → ℂ) : TaylorLogMetric.U1 Λ x G = U1 Λ x G := by sorry
