-- Prove2me | Theorems.hex_d5.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePoint_pairForms_27a6087e4c67
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePoint_pairForms_27a6087e4c67
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:48.687507+00:00
-- url     : https://prove2.me/theorems/d58b58f8-c6b3-5056-acdf-f195cd743c35
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close lattice Point pair Forms 27a6087e4c67: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close lattice Point p
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close lattice Point pair Forms 27a6087e4c67 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close lattice Point pair Forms 27a6087e4c67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/LatticePointPairForms.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/LatticePointPairForms.lean#L33-L39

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
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePoint_pairForms_27a6087e4c67 {R : Type*} [CommRing R] {d i N : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K))
    (e : Fin d × Fin i ≃ Fin (N + 1)) (σ : K →+* R) (w : Fin i → R) :
    latticePoint (pairForms om e) σ w = fun _ t ↦ σ (om (e.symm t).1 : K) * w (e.symm t).2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«latticePoint_pairForms» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePoint_pairForms_27a6087e4c67
