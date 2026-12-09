-- Prove2me | Theorems.hex_a5.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_FamRows_flD_support_finite
-- name    : Formalism.L2.GlobalTheoryTheory.FamRows.flD_support_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:18:03.492945+00:00
-- url     : https://prove2.me/theorems/a54466d7-4825-574b-8431-dd8e6aa0ffa3
-- title:
--   Fam Rows: fl D support finite
-- statement:
--   The Fam Rows construction uses the fl D support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRowsP.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRowsP.lean#L22-L28

import Definitions.hex_24.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_FamRows
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_34.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_FamColP
import Definitions.hex_a8.hex_94.Def_Formalism_LocalToGlobal_GlobalTheory_FamRowsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRows
open Formalism Formalism.HN Formalism.L2.Col Formalism.L2.Indef Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.GlobalTheoryTheory.FamCol
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}

theorem Formalism.L2.GlobalTheoryTheory.FamRows.flD_support_finite (C : ColObj K I) (u : I) : (Function.support (flD C u)).Finite := by sorry
