-- Prove2me | Theorems.hex_b3.hex_e2.Thm_Formalism_L2_SG_Pf_OOCore3_theoremB_fixed_of_expansion_lemmaJ
-- name    : Formalism.L2.SG.Pf.OOCore3.theoremB_fixed_of_expansion_lemmaJ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:57:04.635482+00:00
-- url     : https://prove2.me/theorems/b3e2e736-ba99-51c4-9dbe-434794ec23d7
-- title:
--   OOCore3: theorem B fixed of expansion lemma J
-- statement:
--   The OOCore3 construction uses the theorem B fixed of expansion lemma J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TheoremBFixedOfExpansionLemmaJ.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TheoremBFixedOfExpansionLemmaJ.lean#L108-L113

import Mathlib
import Definitions.hex_08.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HsNormSqEqHilbertSchmidtSq
import Definitions.hex_2f.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TheoremBFixedOfExpansionLemmaJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.BDat Formalism.L2.SG.Pf.JointAmplitudePoints Formalism.L2.SG.Pf.ThmBChain Formalism.L2.SG.RealObj
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OOCore3
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.OOCore3.theoremB_fixed_of_expansion_lemmaJ (hE : Formalism.MainNotions.RotatedPoints.WeightedExpansionRotated) (hA : AmpUnif) (hR : LocalAmplitudeBoundsUniform) :
    StepThmBPinnedC := by sorry
