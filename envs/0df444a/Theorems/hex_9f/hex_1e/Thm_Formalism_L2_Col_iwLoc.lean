-- Prove2me | Theorems.hex_9f.hex_1e.Thm_Formalism_L2_Col_iwLoc
-- name    : Formalism.L2.Col.iwLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:59:09.897107+00:00
-- url     : https://prove2.me/theorems/9f1eaf96-8619-5175-8711-a0b6eee37d3b
-- title:
--   Col: iw Loc
-- statement:
--   The Col construction uses the iw Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHIw.lean#L115-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHIw.lean#L115-L164

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_b1.hex_15.Def_Formalism_LocalToGlobal_Columns_TiedHIw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
open Formalism.L2.Forms (kv redM InJ aOf fcOf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (Ch : Chars X Pr R.m)
  (S : GSplit (Pr := Pr) hc) (u : Pr.Word)
include hX hPr
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.iwLoc : IwLoc hc u (colLevS Ch 0) S.sp := by sorry
