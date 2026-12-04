-- Prove2me | Theorems.hex_96.hex_d4.Thm_Formalism_L2_SG_Pf_CarrierTop_prod_castLE_succ
-- name    : Formalism.L2.SG.Pf.CarrierTop.prod_castLE_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:10:54.1222+00:00
-- url     : https://prove2.me/theorems/96d4cffb-dd82-5c39-aad3-0a95d110f8ef
-- title:
--   Carrier Top: prod cast LE succ
-- statement:
--   The Carrier Top construction uses the prod cast LE succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L42-L45

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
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
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.CarrierTop.prod_castLE_succ (x : Fin (r + 1) → ℂ) (h : r + 1 ≤ r + 1) :
    ∏ i : Fin (r + 1), x (Fin.castLE h i) = (∏ i : Fin r, x (Fin.castLE (Nat.le_succ r) i)) * x (Fin.last r) := by sorry
