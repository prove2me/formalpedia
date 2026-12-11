-- Prove2me | Theorems.hex_a6.hex_23.Thm_Formalism_L2_Col_hs_extUH_pad
-- name    : Formalism.L2.Col.hs_extUH_pad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:37:01.590983+00:00
-- url     : https://prove2.me/theorems/a62359c3-5c7d-5bce-91dd-357447c1fa0f
-- title:
--   Col: hs ext UH pad
-- statement:
--   The Col construction uses the hs ext UH pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HsExtUHLast.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HsExtUHLast.lean#L27-L35

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.hs_extUH_pad {N n : ℕ} (hN : N = n + 1) (g : UF E n) (x : Fin n → E) :
    (extUH hN g).1 (padL E n N x) = padL E n N (g.1 x) := by sorry
