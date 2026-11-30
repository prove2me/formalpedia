-- Prove2me | Theorems.hex_ab.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_castAdd_1dff904e2a4b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_castAdd_1dff904e2a4b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:16:13.535417+00:00
-- url     : https://prove2.me/theorems/abab6d38-7a9e-5b89-9f4b-5e8ad692862e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number rename div Diff cast Add 1dff904e2a4b: P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number rename div Diff cast Add 1dff
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number rename div Diff cast Add 1dff904e2a4b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Pair Number rename div Diff cast Add 1dff904e2a4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L171-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPairNum.lean#L171-L209

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_castAdd_1dff904e2a4b {N r : ℕ} (i : Fin N) (G : MvPolynomial (Fin N) ℤ) :
    rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff (Fin.castAdd r i)
        (rename (Fin.castAdd r) G * rename (Fin.natAdd N) (∏ j : Fin r, X j))) =
      rename (Sum.map (Fin.castAdd r) (Fin.castAdd r))
          (rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff i G)) *
        ∏ j : Fin r, X (Sum.inl (Fin.natAdd N j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPairNumber».«rename_divDiff_castAdd» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_castAdd_1dff904e2a4b
