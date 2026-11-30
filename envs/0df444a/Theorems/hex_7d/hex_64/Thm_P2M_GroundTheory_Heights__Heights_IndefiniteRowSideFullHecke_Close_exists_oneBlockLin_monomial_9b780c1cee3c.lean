-- Prove2me | Theorems.hex_7d.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_oneBlockLin_monomial_9b780c1cee3c
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_oneBlockLin_monomial_9b780c1cee3c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:17.838431+00:00
-- url     : https://prove2.me/theorems/7d643595-876f-57f9-a397-fad943f1d995
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close exists one Block Lin monomial 9b780c1cee3c: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close exists one
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close exists one Block Lin monomial 9b780c1cee3c construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close exists one Block Lin monomial 9b780c1cee3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsOneBlockLinMonomial.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsOneBlockLinMonomial.lean#L132-L146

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_oneBlockLin_monomial_9b780c1cee3c (α : Fin (i + 1) →₀ ℕ) (hα : α ≠ 0) (c : 𝓞 K) :
    ∃ g, g.IsHomogeneous α.degree ∧ oneBlockLin om i g = monomial α c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«exists_oneBlockLin_monomial» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_exists_oneBlockLin_monomial_9b780c1cee3c
