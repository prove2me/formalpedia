-- Prove2me | Theorems.hex_a9.hex_e3.Thm_P2M_GlobalTheory_UnipMean_trace_single_mul__4de4b1802482
-- name    : P2M_GlobalTheory_UnipMean_trace_single_mul__4de4b1802482
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:06:19.254162+00:00
-- url     : https://prove2.me/theorems/a9e384fa-f2da-5da5-8181-0d663550d3d9
-- title:
--   P2 M Global Theory Unip Mean trace single mul  4de4b1802482: P2 M Global Theory Unip Mean trace single mul  4de4b1802482
-- statement:
--   The P2 M Global Theory Unip Mean trace single mul  4de4b1802482 construction uses the P2 M Global Theory Unip Mean trace single mul  4de4b1802482 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L159-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L159-L161

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean

theorem P2M_GlobalTheory_UnipMean_trace_single_mul__4de4b1802482 {R : Type} [CommRing R] {a b : ℕ} (i : Fin a) (j : Fin b) (w : R)
    (u : Matrix (Fin a) (Fin b) R) : (Matrix.single j i w * u).trace = u i j * w := by sorry

alias «GlobalTheory».«UnipMean».«trace_single_mul'» := P2M_GlobalTheory_UnipMean_trace_single_mul__4de4b1802482
