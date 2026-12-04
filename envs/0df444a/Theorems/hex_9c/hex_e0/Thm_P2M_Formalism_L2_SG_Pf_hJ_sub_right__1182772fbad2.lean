-- Prove2me | Theorems.hex_9c.hex_e0.Thm_P2M_Formalism_L2_SG_Pf_hJ_sub_right__1182772fbad2
-- name    : P2M_Formalism_L2_SG_Pf_hJ_sub_right__1182772fbad2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:00:05.693608+00:00
-- url     : https://prove2.me/theorems/9ce01331-1c0a-5db6-838c-6e90faa3a3df
-- title:
--   P2 M Formalism L2 SG Pf h J sub right  1182772fbad2: P2 M Formalism L2 SG Pf h J sub right  1182772fbad2
-- statement:
--   The P2 M Formalism L2 SG Pf h J sub right  1182772fbad2 construction uses the P2 M Formalism L2 SG Pf h J sub right  1182772fbad2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SCompact.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SCompact.lean#L98-L100

import Mathlib
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
variable {n : ℕ} (ε : Fin n → Bool)

theorem P2M_Formalism_L2_SG_Pf_hJ_sub_right__1182772fbad2 (x y y' : Fin n → ℂ) : hJ ε x (y - y') = hJ ε x y - hJ ε x y' := by sorry

alias «Formalism».«L2».«SG».«Pf».«hJ_sub_right'» := P2M_Formalism_L2_SG_Pf_hJ_sub_right__1182772fbad2
