-- Prove2me | Theorems.hex_4f.hex_40.Thm_Formalism_L2_SG_LocWSOf_isTransp_iff
-- name    : Formalism.L2.SG.LocWSOf.isTransp_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:36:38.077494+00:00
-- url     : https://prove2.me/theorems/4f409566-7e61-5ccf-b3ad-8b2dabdcb937
-- title:
--   Loc WSOf: is Transp iff
-- statement:
--   The Loc WSOf construction uses the is Transp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LocWSOf.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LocWSOf.lean#L53-L59

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocWSOf

theorem Formalism.L2.SG.LocWSOf.isTransp_iff {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) (g : ℝ) (k r : ℕ)
    (Q : Matrix (Fin X.B.I.n) (Fin (2 * r + k + 1)) ℂ) (Qi : Matrix (Fin (2 * r + k + 1)) (Fin X.B.I.n) ℂ) :
    Formalism.L2.SG.RealObj.IsTransp X v g k r Q Qi ↔
      IsTranspC X v (-(Complex.I * (g : ℂ)) / (2 * (Real.pi : ℂ))) k r Q Qi := by sorry
