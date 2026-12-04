-- Prove2me | Theorems.hex_b3.hex_b4.Thm_Formalism_L2_Col_disjoint_of_ok
-- name    : Formalism.L2.Col.disjoint_of_ok
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:00:44.641335+00:00
-- url     : https://prove2.me/theorems/b3b4a49a-f0d1-5aba-a12d-915e2f13a328
-- title:
--   Col: disjoint of ok
-- statement:
--   The Col construction uses the disjoint of ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelHost.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelHost.lean#L135-L138

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.disjoint_of_ok (hPr : Pr.Ok) (u : Pr.Word) : Disjoint (Pr.vT u) Pr.vGs := by sorry
