-- Prove2me | Theorems.hex_b2.hex_de.Thm_P2M_Formalism_IndefR_Eqv_actO_inv__085c11485d42
-- name    : P2M_Formalism_IndefR_Eqv_actO_inv__085c11485d42
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:05:17.814809+00:00
-- url     : https://prove2.me/theorems/b2ded87f-f1ce-580a-8ffe-dd4d89a6fd81
-- title:
--   P2 M Formalism Indef R Eqv act O inv  085c11485d42: P2 M Formalism Indef R Eqv act O inv  085c11485d42
-- statement:
--   The P2 M Formalism Indef R Eqv act O inv  085c11485d42 construction uses the P2 M Formalism Indef R Eqv act O inv  085c11485d42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EFinSmulEqOfFinPart.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EFinSmulEqOfFinPart.lean#L33-L34

import Definitions.hex_80.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SumMLSqLeSq
import Definitions.hex_53.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthNorm
import Definitions.hex_8a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EFinSmulEqOfFinPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}

theorem P2M_Formalism_IndefR_Eqv_actO_inv__085c11485d42 (g : GA D S) (h : GA D T) (x : WO S T) : actO S T g⁻¹ h⁻¹ (actO S T g h x) = x := by sorry

alias «Formalism».«IndefR».«Eqv».«actO_inv'» := P2M_Formalism_IndefR_Eqv_actO_inv__085c11485d42
