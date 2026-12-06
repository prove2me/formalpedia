-- Prove2me | Theorems.hex_53.hex_1b.Thm_DiscreteGroups_sglob_DzType_Rt_serLocLe_of
-- name    : DiscreteGroups.sglob.DzType.Rt.serLocLe_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:47:16.079662+00:00
-- url     : https://prove2.me/theorems/531b8732-44cb-5e67-b4be-b7de60907fd1
-- title:
--   Rt: ser Loc Le of
-- statement:
--   The Rt construction uses the ser Loc Le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/SerLocOfTiesLe.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/SerLocOfTiesLe.lean#L25-L28

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_f1.hex_2b.Def_Development_DiscreteGroups_GlobalIrreducibility_IneEqOfHasGreenLe
import Definitions.hex_e8.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe
import Definitions.hex_11.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_SerLocOfTiesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.TypeLeaf GlobalTheory.SerSys GlobalTheory.SerSys.Bridge
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.Bridge.factT

theorem DiscreteGroups.sglob.DzType.Rt.serLocLe_of (D : D7) (L : ∀ k, LabelDatum (D.host.g k)) (rc : Corr D) (hG : Green)
    (hL : LabTie D L) (hU : IneUnr D) (hC : LocComp D rc) (hP : LabParamLe D.R.nV D L rc) : SerLoc D := by sorry
