-- Prove2me | Theorems.hex_65.hex_77.Thm_Formalism_L2_SG_Pf_CarrierTop_ptEntry_app_ge
-- name    : Formalism.L2.SG.Pf.CarrierTop.ptEntry_app_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:26:03.441324+00:00
-- url     : https://prove2.me/theorems/65776508-ddfe-531c-8e17-373324732be3
-- title:
--   Carrier Top: pt Entry app ge
-- statement:
--   The Carrier Top construction uses the pt Entry app ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L87-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L87-L101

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

theorem Formalism.L2.SG.Pf.CarrierTop.ptEntry_app_ge {K : Type*} [Zero K] : ∀ (L0 L1 : List (K × ℕ)) (i j : ℕ),
    (L0.map Prod.snd).sum ≤ i →
    ptEntry (L0 ++ L1) i j =
      if (L0.map Prod.snd).sum ≤ j then ptEntry L1 (i - (L0.map Prod.snd).sum) (j - (L0.map Prod.snd).sum) else 0
  := by sorry
