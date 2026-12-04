-- Prove2me | Theorems.hex_77.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_CFin_Tri_cT_one__08dc95b85052
-- name    : P2M_GlobalTheory_CompanionTheory_CFin_Tri_cT_one__08dc95b85052
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:20:19.259078+00:00
-- url     : https://prove2.me/theorems/770815e2-0648-5434-aae7-ee1e75c8fa35
-- title:
--   P2 M Global Theory Companion Theory CFin Tri c T one  08dc95b85052: P2 M Global Theory Companion Theory CFin Tri c T one  08dc95b85052
-- statement:
--   The P2 M Global Theory Companion Theory CFin Tri c T one  08dc95b85052 construction uses the P2 M Global Theory Companion Theory CFin Tri c T one  08dc95b85052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameStabilizerFlagCriterion.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameStabilizerFlagCriterion.lean#L98-L100

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_d7.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameStabilizerFlagCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Tri

theorem P2M_GlobalTheory_CompanionTheory_CFin_Tri_cT_one__08dc95b85052 {L : Type} [Field L] (s : L →+* L) {a : Type} [DecidableEq a] :
    cT s (1 : Matrix a a L) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«CFin».«Tri».«cT_one'» := P2M_GlobalTheory_CompanionTheory_CFin_Tri_cT_one__08dc95b85052
