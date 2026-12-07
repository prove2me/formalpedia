-- Prove2me | Theorems.hex_56.hex_de.Thm_P2M_GlobalTheory_ArchHalfTurn_norm_toMixed_le__53bfc0ba0d19
-- name    : P2M_GlobalTheory_ArchHalfTurn_norm_toMixed_le__53bfc0ba0d19
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:33.935642+00:00
-- url     : https://prove2.me/theorems/56dea508-8639-57cf-9a05-3075a5721bb1
-- title:
--   P2 M Global Theory Arch Half Turn norm to Mixed le  53bfc0ba0d19: P2 M Global Theory Arch Half Turn norm to Mixed le  53bfc0ba0d19
-- statement:
--   The P2 M Global Theory Arch Half Turn norm to Mixed le  53bfc0ba0d19 construction uses the P2 M Global Theory Arch Half Turn norm to Mixed le  53bfc0ba0d19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L88-L96

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchHalfTurn

theorem P2M_GlobalTheory_ArchHalfTurn_norm_toMixed_le__53bfc0ba0d19 (F : Type) [Field F] [NumberField F] (y : InfiniteAdeleRing F) :
    ‖InfiniteAdeleRing.ringEquiv_mixedSpace F y‖ ≤ ∑ v, ‖y v‖ := by sorry

alias «GlobalTheory».«ArchHalfTurn».«norm_toMixed_le'» := P2M_GlobalTheory_ArchHalfTurn_norm_toMixed_le__53bfc0ba0d19
