-- Prove2me | Theorems.hex_95.hex_91.Thm_Formalism_L2_SG_Pf_CarrierTop_ptEntry_app_lt
-- name    : Formalism.L2.SG.Pf.CarrierTop.ptEntry_app_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:26:22.644928+00:00
-- url     : https://prove2.me/theorems/9591798e-3534-5122-bde9-41ffa070a279
-- title:
--   Carrier Top: pt Entry app lt
-- statement:
--   The Carrier Top construction uses the pt Entry app lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L79-L85

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism.MainNotions.S (Point ptMat ptEntry)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierTop
open Formalism.L2.SG.RealObj

theorem Formalism.L2.SG.Pf.CarrierTop.ptEntry_app_lt {K : Type*} [Zero K] : ∀ (L0 L1 : List (K × ℕ)) (i j : ℕ),
    i < (L0.map Prod.snd).sum → j < (L0.map Prod.snd).sum → ptEntry (L0 ++ L1) i j = ptEntry L0 i j
  := by sorry
