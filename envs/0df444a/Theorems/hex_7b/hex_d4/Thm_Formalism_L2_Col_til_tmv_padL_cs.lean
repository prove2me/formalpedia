-- Prove2me | Theorems.hex_7b.hex_d4.Thm_Formalism_L2_Col_til_tmv_padL_cs
-- name    : Formalism.L2.Col.til_tmv_padL_cs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T01:06:02.454177+00:00
-- url     : https://prove2.me/theorems/7bd4765d-206f-57ea-91b6-62045fa62957
-- title:
--   Col: til tmv pad L cs
-- statement:
--   The Col construction uses the til tmv pad L cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L19-L26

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.til_tmv_padL_cs (n : ℕ) {R : Type} [CommRing R] (φ : E →+* R) (a b : Fin n) :
    ((LinearMap.toMatrix' (padL E n (n + 1))).map φ) a.castSucc b = if a = b then 1 else 0 := by sorry
