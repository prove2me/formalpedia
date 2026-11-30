-- Prove2me | Theorems.hex_d1.hex_cc.Thm_UpperTheory_V_KT_sx_exact
-- name    : UpperTheory.V.KT.sx_exact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:30:07.916132+00:00
-- url     : https://prove2.me/theorems/d1ccfad8-57a4-54f3-b511-60a658b1e8ca
-- title:
--   KT: sx exact
-- statement:
--   The KT construction uses the sx exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Assembly.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Assembly.lean#L14-L17

import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
import Definitions.hex_7c.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ColsMinSmul
import Definitions.hex_c6.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ImportsAlt
import Definitions.hex_41.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Orbnum
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
import Definitions.hex_7e.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TupExact
import Definitions.hex_de.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsBoundOf
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_71.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V
open UpperTheory UpperTheory.V UpperTheory.V.KT

theorem UpperTheory.V.KT.sx_exact (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N m : ℕ) :
    KH.FaceExactTo (Sx L N) (Sx.face L N) m := by sorry
