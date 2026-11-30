-- Prove2me | Theorems.hex_58.hex_26.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isDualBasis_pairForms_52178eeeea27
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isDualBasis_pairForms_52178eeeea27
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:47.070609+00:00
-- url     : https://prove2.me/theorems/5826098a-199c-5b0a-b707-62899cacc3a1
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is Dual Basis pair Forms 52178eeeea27: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is Dual Basis p
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is Dual Basis pair Forms 52178eeeea27 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close is Dual Basis pair Forms 52178eeeea27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/LatticePointPairForms.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/LatticePointPairForms.lean#L41-L50

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_5a.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LineDegreeBundleStatement
import Definitions.hex_ee.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LatticePointPairForms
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
open NumberField Matrix TensorProduct ComplexAt
open scoped ComplexOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isDualBasis_pairForms_52178eeeea27 {e' r N : ℕ} (om : Module.Basis (Fin (e' + 1)) ℤ (𝓞 K))
    (e : Fin (e' + 1) × Fin (r + 1) ≃ Fin (N + 1)) :
    IsDualBasis (HermLattice.standard K (r + 1)).lattice (pairForms om e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«isDualBasis_pairForms» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isDualBasis_pairForms_52178eeeea27
