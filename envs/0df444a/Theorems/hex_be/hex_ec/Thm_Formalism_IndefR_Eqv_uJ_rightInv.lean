-- Prove2me | Theorems.hex_be.hex_ec.Thm_Formalism_IndefR_Eqv_uJ_rightInv
-- name    : Formalism.IndefR.Eqv.uJ_rightInv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:56:50.939097+00:00
-- url     : https://prove2.me/theorems/beecd728-d48b-5f19-bd00-2a3785b90c08
-- title:
--   Eqv: u J right Inv
-- statement:
--   The Eqv construction uses the u J right Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/UnimodGA.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/UnimodGA.lean#L54-L58

import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_e2.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_UnimodP
import Definitions.hex_ac.hex_d7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJUnimod
import Definitions.hex_25.hex_12.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_AdUnimod
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Eqv.uJ_rightInv {n : ℕ} (ε : Fin n → Bool) (μ : Measure (Formalism.REAL.UJ ε)) (hμ : μ.IsHaarMeasure) :
    μ.IsMulRightInvariant := by sorry
