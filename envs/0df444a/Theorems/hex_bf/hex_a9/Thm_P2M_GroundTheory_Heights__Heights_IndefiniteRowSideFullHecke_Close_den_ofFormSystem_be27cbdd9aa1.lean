-- Prove2me | Theorems.hex_bf.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_ofFormSystem_be27cbdd9aa1
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_ofFormSystem_be27cbdd9aa1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:17.33934+00:00
-- url     : https://prove2.me/theorems/bfa9cbe5-251f-5777-a092-a7d10c627cf1
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den of Form System be27cbdd9aa1: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den of Form System be
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den of Form System be27cbdd9aa1 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close den of Form System be27cbdd9aa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L163-L167

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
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
open MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
variable {D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_ofFormSystem_be27cbdd9aa1 {D : Heights.AddBlockData P} {d : ι → ℕ}
    {g : ((k : ι) → Fin (n k + 1)) → Fin (D.size + 1) → MvPolynomial (Coord n) ℤ}
    (h : D.IsFormSystem d g) {r : ℕ} {f : Fin r → MvPolynomial (Coord n) ℤ} {δ : Fin r → ι → ℕ}
    (hf : P.IsHomogGenerators f δ) :
    D.den d g f δ = den (ChartForms.ofFormSystem h) (GenSystem.ofIsHomogGenerators hf) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«den_ofFormSystem» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_ofFormSystem_be27cbdd9aa1
