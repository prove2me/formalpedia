-- Prove2me | Theorems.hex_9e.hex_c2.Thm_GlobalTheory_T_tw_e0_mu0_eq_eMu0_zero
-- name    : GlobalTheory.T.tw_e0_mu0_eq_eMu0_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:56:52.456803+00:00
-- url     : https://prove2.me/theorems/9ec24eb8-a51a-5ee9-befd-7398d4789200
-- title:
--   T: tw e0 mu0 eq e Mu0 zero
-- statement:
--   The T construction uses the tw e0 mu0 eq e Mu0 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepZeroFormIdentificationRefTupleEqIdStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepZeroFormIdentificationRefTupleEqIdStatement.lean#L9-L10

import Mathlib
import Definitions.hex_61.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroFormIdentificationRefTupleEqId
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_6c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroFormIdentificationRefTupleEqIdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tw_e0_mu0_eq_eMu0_zero : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word), (I.tw l l0 Z).e0 u (I.rec7 l Z).what₂.mu0 = (I.tw l l0 Z).eMu0 u 0 (Nat.zero_le _) := by sorry
