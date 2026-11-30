-- Prove2me | Theorems.hex_b3.hex_9a.Thm_Formalism_L2_SG_Count_projCuspRows_of_end
-- name    : Formalism.L2.SG.Count.projCuspRows_of_end
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:17.853498+00:00
-- url     : https://prove2.me/theorems/b39a5507-6230-584a-a061-00ae450048e3
-- title:
--   Count: proj Cusp Rows of end
-- statement:
--   The Count construction uses the proj Cusp Rows of end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L97-L100

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_OnePlaceEstimates_GapAndSizeRange_toC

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

theorem Formalism.L2.SG.Count.projCuspRows_of_end (D : Formalism.BasicNotions.D7) (B : RowsAut) {n₀ : ℕ} {A C b h : ℝ} (hn₀ : 1 ≤ n₀) (hC : 46 ≤ C)
    (ha1 : adm1 D) (ha2 : adm2 D) (ha8 : adm8 D) (hdec : DiscreteSeriesDecayBound D) (hloc : LocalProjectorRealPlace D) (hE : cu_StepsEnd n₀ A C)
    (hX : (toC B b h).HypB n₀ A) (t1 : (toC B b h).GapAboveThreeHalvesPower) (t2 : (toC B b h).GapAboveSquareRootThreshold C) : ProjCuspRows B b h := by sorry
