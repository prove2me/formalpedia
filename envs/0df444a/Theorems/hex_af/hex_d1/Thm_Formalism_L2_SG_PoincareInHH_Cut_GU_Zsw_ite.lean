-- Prove2me | Theorems.hex_af.hex_d1.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_Zsw_ite
-- name    : Formalism.L2.SG.PoincareInHH.Cut.GU.Zsw_ite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:59:50.007515+00:00
-- url     : https://prove2.me/theorems/afd1c08f-2177-5eff-94cd-7d39c13d818a
-- title:
--   GU: Zsw ite
-- statement:
--   The GU construction uses the Zsw ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuProj.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuProj.lean#L34-L45

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.PoincareInHH.Cut.GU.Zsw_ite {m : ℕ} {u v : VA X.B.I} {c d : Fin m} (x : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
    (h : ZMod' X.B.I X.B.g (hA X.B.I u v - if c = d then x else 0)) :
    ZMod' X.B.I X.B.g ((if d = c then sigA X.B.I x else 0) - hA X.B.I v u) := by sorry
