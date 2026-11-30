-- Prove2me | Theorems.hex_74.hex_86.Thm_Formalism_L2_SG_PoincareInHH_Cut_cols_dim_of_neat
-- name    : Formalism.L2.SG.PoincareInHH.Cut.cols_dim_of_neat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:59:52.458993+00:00
-- url     : https://prove2.me/theorems/74868ee8-e998-5cd9-9043-f85de8e73b38
-- title:
--   Cut: cols dim of neat
-- statement:
--   The Cut construction uses the cols dim of neat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHNeat.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHNeat.lean#L20-L25

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.cols_dim_of_neat (hK : X.LevelSubgroupCharacter) (hN : NeatKu X u hK) (hC : ClassFin X u hK) :
    FiniteDimensional ℂ (Cu X u hK) ∧
      Module.finrank ℂ (Cu X u hK) =
        Module.finrank ℂ (X.Vpi u) * Nat.card (Formalism.L2.SG.ColsDim.Classes (iotaF X u) (Ku X u hK)) := by sorry
