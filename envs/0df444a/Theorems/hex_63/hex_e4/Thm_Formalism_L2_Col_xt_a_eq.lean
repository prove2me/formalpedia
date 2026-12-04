-- Prove2me | Theorems.hex_63.hex_e4.Thm_Formalism_L2_Col_xt_a_eq
-- name    : Formalism.L2.Col.xt_a_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:43.926875+00:00
-- url     : https://prove2.me/theorems/63e439ae-1d2e-507f-8c2d-1ae92a593262
-- title:
--   Col: xt a eq
-- statement:
--   The Col construction uses the xt a eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiTopTilRefHolds.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiTopTilRefHolds.lean#L68-L73

import Definitions.hex_c5.hex_02.Def_Formalism_LocalToGlobal_Columns_XtIntAtQpow
import Definitions.hex_a0.hex_84.Def_Formalism_LocalToGlobal_Columns_XiTopTilRefHolds
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.xt_a_eq {m2 : ℕ} (hm : R.m = m2 + 2) : R.r + (R.m - 1) * R.t = R.N (m2 + 1) := by sorry
