-- Prove2me | Theorems.hex_80.hex_4a.Thm_Formalism_L2_Col_til_tmv_piT_sub_one
-- name    : Formalism.L2.Col.til_tmv_piT_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T01:06:44.530357+00:00
-- url     : https://prove2.me/theorems/804a652b-d457-5afc-9e9b-0b545fe45f93
-- title:
--   Col: til tmv pi T sub one
-- statement:
--   The Col construction uses the til tmv pi T sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L85-L95

import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.til_tmv_piT_sub_one (hPr : Pr.Ok) (u : Pr.Word) (w : Pr.vGs) : Pr.piT u - 1 ∈ w.1.asIdeal := by sorry
