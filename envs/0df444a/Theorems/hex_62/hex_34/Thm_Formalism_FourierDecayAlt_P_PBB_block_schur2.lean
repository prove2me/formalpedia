-- Prove2me | Theorems.hex_62.hex_34.Thm_Formalism_FourierDecayAlt_P_PBB_block_schur2
-- name    : Formalism.FourierDecayAlt.P.PBB.block_schur2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:50:23.841619+00:00
-- url     : https://prove2.me/theorems/62340d54-41b1-5f72-bf91-e07ea574142c
-- title:
--   PBB: block schur2
-- statement:
--   The PBB construction uses the block schur2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBBLiftV.lean#L20-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBBLiftV.lean#L20-L51

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBB.block_schur2 {X ι : Type} [Fintype ι] (Y : Finset X) (κa κw κb : X → X → ℂ)
    (hκ : KB.BlockPSD Y Y κa κw κb) (a w b : ι → X → X → ℂ) (hB : ∀ v, KB.BlockPSD Y Y (a v) (w v) (b v)) :
    ‖∑ p ∈ Y, ∑ q ∈ Y, κw p q * ∏ v, w v p q‖ ≤
      ((∑ p ∈ Y, ∑ q ∈ Y, κa p q * ∏ v, a v p q).re + (∑ p ∈ Y, ∑ q ∈ Y, κb p q * ∏ v, b v p q).re) / 2 := by sorry
