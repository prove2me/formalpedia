-- Prove2me | Theorems.hex_98.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_eval__oneBlockPt_7e9a598523fe
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_eval__oneBlockPt_7e9a598523fe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:16.365759+00:00
-- url     : https://prove2.me/theorems/98fcb44e-d66b-5dba-be0e-10280788f847
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval  one Block Pt 7e9a598523fe: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval  one Block Pt 7e
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval  one Block Pt 7e9a598523fe construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close eval  one Block Pt 7e9a598523fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsOneBlockLinMonomial.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsOneBlockLinMonomial.lean#L82-L90

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
variable {K : Type} [Field K] {d : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) (i : ℕ)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_eval__oneBlockPt_7e9a598523fe [NumberField K] (g : MvPolynomial (Σ _ : Unit, Fin d × Fin (i + 1)) ℤ) :
    eval₂ (Int.castRingHom _) (oneBlockPt om i) g = affEval i (oneBlockLin om i g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«eval₂_oneBlockPt» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_eval__oneBlockPt_7e9a598523fe
