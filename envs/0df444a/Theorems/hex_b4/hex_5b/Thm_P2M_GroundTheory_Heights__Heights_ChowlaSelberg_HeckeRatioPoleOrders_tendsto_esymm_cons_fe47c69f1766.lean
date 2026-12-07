-- Prove2me | Theorems.hex_b4.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_esymm_cons_fe47c69f1766
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_esymm_cons_fe47c69f1766
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:26.772486+00:00
-- url     : https://prove2.me/theorems/b45b2e3c-896b-54ac-989c-eb68df3a8aa6
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto esymm cons fe47c69f1766: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto esymm con
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto esymm cons fe47c69f1766 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Pole Orders tendsto esymm cons fe47c69f1766 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoleOrders.lean#L37-L45

import Mathlib
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
import Definitions.hex_6f.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoleOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane Filter Topology Complex
open scoped Real
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoleOrders

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_esymm_cons_fe47c69f1766 {α : Type*} {l : Filter α} {f : α → ℂ} {x : ℂ} {M : α → Multiset ℂ}
    {N : Multiset ℂ} (hf : Tendsto f l (𝓝 x))
    (hM : ∀ k, Tendsto (fun t ↦ (M t).esymm k) l (𝓝 (N.esymm k))) (k : ℕ) :
    Tendsto (fun t ↦ (f t ::ₘ M t).esymm k) l (𝓝 ((x ::ₘ N).esymm k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioPoleOrders».«tendsto_esymm_cons» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoleOrders_tendsto_esymm_cons_fe47c69f1766
