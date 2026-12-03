-- Prove2me | Theorems.hex_89.hex_8a.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_sum_mL
-- name    : Formalism.L2.SG.PoincareInHH.Cut.GU.sum_mL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:59:49.957852+00:00
-- url     : https://prove2.me/theorems/898a6eda-a4d0-5225-8d49-b795b4fe16ae
-- title:
--   GU: sum m L
-- statement:
--   The GU construction uses the sum m L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuProj.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuProj.lean#L53-L56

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

theorem Formalism.L2.SG.PoincareInHH.Cut.GU.sum_mL {m : ℕ} (c : Fin m → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (b : Fin m → VA X.B.I)
    (hc : ∀ i, ZMod' X.B.I X.B.g (c i)) (hb : ∀ i, b i ∈ X.B.I.Lf) :
    ∑ i, c i • b i ∈ mL X.B.I X.B.g := by sorry
