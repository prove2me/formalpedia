-- Prove2me | Theorems.hex_cd.hex_50.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_Mo_le_Qs
-- name    : Formalism.L2.SG.PoincareInHH.Cut.GU.Mo_le_Qs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:47:15.507035+00:00
-- url     : https://prove2.me/theorems/cd50539c-1f68-540e-870f-ce21e514f8cb
-- title:
--   GU: Mo le Qs
-- statement:
--   The GU construction uses the Mo le Qs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuCore.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuCore.lean#L25-L28

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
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
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.PoincareInHH.Cut.GU.Mo_le_Qs {f : VA X.B.I} (hf : f ∈ X.B.I.Lf) (T : Set (VA X.B.I))
    (hT : ∀ s ∈ T, ZMod' X.B.I X.B.g (hA X.B.I f s)) :
    unitaryCongruence.Mo X.B.I X.B.g T ≤ unitaryCongruence.Qs X.B.I X.B.g f := by sorry
