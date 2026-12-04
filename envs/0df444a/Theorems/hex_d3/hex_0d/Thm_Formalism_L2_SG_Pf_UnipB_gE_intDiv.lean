-- Prove2me | Theorems.hex_d3.hex_0d.Thm_Formalism_L2_SG_Pf_UnipB_gE_intDiv
-- name    : Formalism.L2.SG.Pf.UnipB.gE_intDiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:45:56.193234+00:00
-- url     : https://prove2.me/theorems/d30d84f0-4c14-567a-b9f5-9e6d63527883
-- title:
--   Unip B: g E int Div
-- statement:
--   The Unip B construction uses the g E int Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/PrincipalCongruenceMemLevel.lean#L255-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/PrincipalCongruenceMemLevel.lean#L255-L287

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.Pf.UnipB.gE_intDiv {dB dB' t : ℕ} (hdB0 : 0 < dB) (hdB'0 : 0 < dB') (hdB : IntDiv 1 ((dB : X.B.I.E) • Bm X))
    (hdB' : IntDiv 1 ((dB' : X.B.I.E) • Bm' X)) {Y : Matrix (Kap X) (Kap X) X.B.I.E}
    (hY : IntDiv (2 ^ N0 D * (dB * dB' * t)) Y) : IntDiv t (gE X Y - 1) := by sorry
