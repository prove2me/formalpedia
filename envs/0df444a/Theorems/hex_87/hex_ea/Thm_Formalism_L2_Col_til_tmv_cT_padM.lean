-- Prove2me | Theorems.hex_87.hex_ea.Thm_Formalism_L2_Col_til_tmv_cT_padM
-- name    : Formalism.L2.Col.til_tmv_cT_padM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:37.690479+00:00
-- url     : https://prove2.me/theorems/87ea7458-3420-5c6a-a6f3-11a7374e89dd
-- title:
--   Col: til tmv c T pad M
-- statement:
--   The Col construction uses the til tmv c T pad M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L28-L31

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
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
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.Col.til_tmv_cT_padM (σ : R →+* R) (A : Matrix (Fin n) (Fin n) R) : cT σ (padM R n A) = padM R n (cT σ A) := by sorry
