-- Prove2me | Theorems.hex_6f.hex_dc.Thm_Formalism_L2_SG_Count_geometric_count_of_borel
-- name    : Formalism.L2.SG.Count.geometric_count_of_borel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:16.854481+00:00
-- url     : https://prove2.me/theorems/6fdc81d0-ba82-5f78-b3e4-17c101f1cd5f
-- title:
--   Count: geometric count of borel
-- statement:
--   The Count construction uses the geometric count of borel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L141-L146

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG

theorem Formalism.L2.SG.Count.geometric_count_of_borel (hB : LitS.BorelFinVol) (hL : ∀ I : AutInst, LatCount I) (hT : LitS.ReductionTau)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {A C cb cε Cv Cd Cq : ℝ}
    (hG : ∀ X : CData, X.HypC n₀ A C cb → GeoS X cε Cv Cd Cq) : VolumeCountGeometryConditions n₀ A C cb cε Cv Cd Cq := by sorry
