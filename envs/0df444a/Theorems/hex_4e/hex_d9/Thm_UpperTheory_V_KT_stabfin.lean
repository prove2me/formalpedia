-- Prove2me | Theorems.hex_4e.hex_d9.Thm_UpperTheory_V_KT_stabfin
-- name    : UpperTheory.V.KT.stabfin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:26:15.049175+00:00
-- url     : https://prove2.me/theorems/4ed9af11-55ba-5b6c-82df-314ffcbdde44
-- title:
--   KT: stabfin
-- statement:
--   The KT construction uses the stabfin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Stabfin.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Stabfin.lean#L10-L50

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
import Definitions.hex_ff.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Spanpsd
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Exbasis
import Definitions.hex_28.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Stabfin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.stabfin :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (v : Vx L N),
    Finite (MulAction.stabilizer (Gm L N) v) := by sorry
