-- Prove2me | Theorems.hex_5a.hex_e0.Thm_GlobalTheory_ThK_LemF_QuotInv_PowSet_mul_quad
-- name    : GlobalTheory.ThK.LemF.QuotInv.PowSet.mul_quad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:03.095217+00:00
-- url     : https://prove2.me/theorems/5ae034bb-cf10-59c9-8e82-9e01bda071a8
-- title:
--   Pow Set: mul quad
-- statement:
--   The Pow Set construction uses the mul quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerRelativelyCompact.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerRelativelyCompact.lean#L18-L26

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_82.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.PowSet

theorem GlobalTheory.ThK.LemF.QuotInv.PowSet.mul_quad {R A : Type} [CommRing R] [Ring A] [Algebra R A] (M : A) (h : M ^ 3 = 0) (s t s' t' : R) :
    (1 + s • M + t • M ^ 2) * (1 + s' • M + t' • M ^ 2) = 1 + (s + s') • M + (t + t' + s * s') • M ^ 2 := by sorry
