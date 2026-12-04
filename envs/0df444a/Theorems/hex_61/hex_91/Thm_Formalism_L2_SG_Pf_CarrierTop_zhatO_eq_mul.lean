-- Prove2me | Theorems.hex_61.hex_91.Thm_Formalism_L2_SG_Pf_CarrierTop_zhatO_eq_mul
-- name    : Formalism.L2.SG.Pf.CarrierTop.zhatO_eq_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:09:26.879481+00:00
-- url     : https://prove2.me/theorems/61915bb0-a64f-5aa7-8888-6399184203fe
-- title:
--   Carrier Top: zhat O eq mul
-- statement:
--   The Carrier Top construction uses the zhat O eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L49-L54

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

theorem Formalism.L2.SG.Pf.CarrierTop.zhatO_eq_mul (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    RealObj.ZhatO Z = Matrix.diagonal (fun _ => 1) * Z * Matrix.diagonal (sgnV r) := by sorry
