-- Prove2me | Theorems.hex_92.hex_78.Thm_P2M_Formalism_L2_SG_Pf_WFL_gram_apply__ecef2a6ad796
-- name    : P2M_Formalism_L2_SG_Pf_WFL_gram_apply__ecef2a6ad796
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:58:14.1475+00:00
-- url     : https://prove2.me/theorems/92789080-45f0-5a6d-a97b-112ea03c0f4c
-- title:
--   P2 M Formalism L2 SG Pf WFL gram apply  ecef2a6ad796: P2 M Formalism L2 SG Pf WFL gram apply  ecef2a6ad796
-- statement:
--   The P2 M Formalism L2 SG Pf WFL gram apply  ecef2a6ad796 construction uses the P2 M Formalism L2 SG Pf WFL gram apply  ecef2a6ad796 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselFrame.lean#L344-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselFrame.lean#L344-L348

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature

theorem P2M_Formalism_L2_SG_Pf_WFL_gram_apply__ecef2a6ad796 {n : ℕ} (G M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (Mᴴ * G * M) i j = star (fun t => M t i) ⬝ᵥ (G *ᵥ fun t => M t j) := by sorry

alias «Formalism».«L2».«SG».«Pf».«WFL».«gram_apply'» := P2M_Formalism_L2_SG_Pf_WFL_gram_apply__ecef2a6ad796
