-- Prove2me | Theorems.hex_74.hex_72.Thm_P2M_GlobalTheory_HeckeLifts__tw_map_pow_2d8f3fb89bc7
-- name    : P2M_GlobalTheory_HeckeLifts__tw_map_pow_2d8f3fb89bc7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:02.862254+00:00
-- url     : https://prove2.me/theorems/7472f2d6-e774-5dc1-9fda-75f50f9f494a
-- title:
--   P2 M Global Theory Hecke Lifts  tw map pow 2d8f3fb89bc7: P2 M Global Theory Hecke Lifts  tw map pow 2d8f3fb89bc7
-- statement:
--   The P2 M Global Theory Hecke Lifts  tw map pow 2d8f3fb89bc7 construction uses the P2 M Global Theory Hecke Lifts  tw map pow 2d8f3fb89bc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L35-L38

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Definitions.hex_1e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeThetaLiftTwistedModelIffUntwisted
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open Formalism.L2.Col
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.HeckeLifts₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {s : Bool} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem P2M_GlobalTheory_HeckeLifts__tw_map_pow_2d8f3fb89bc7 (a : Module.End ℂ E) (k : ℕ) : (Tw.map s (a ^ k) : Module.End ℂ (Tw s E)) = Tw.map s a ^ k := by sorry

alias «GlobalTheory».«HeckeLifts₂».«tw_map_pow» := P2M_GlobalTheory_HeckeLifts__tw_map_pow_2d8f3fb89bc7
