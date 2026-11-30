-- Prove2me | Theorems.hex_9e.hex_cb.Thm_Paper_Hypergraph_rounding_volume_factor_le
-- name    : Paper.Hypergraph.rounding_volume_factor_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T11:56:23.051037+00:00
-- url     : https://prove2.me/theorems/9ecb9eb2-4e49-49f7-8595-80de27bcad20
-- title:
--   Hypergraph: rounding volume factor le
-- statement:
--   The Hypergraph construction uses the rounding volume factor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lnz/sparse-incidence-homomorphisms/blob/eaaead474600dd01474cf7d9504262daa49db386/Paper/BalancedRounding.lean#L19-L22
-- source:
--   https://github.com/lnz/sparse-incidence-homomorphisms/blob/eaaead474600dd01474cf7d9504262daa49db386/Paper/BalancedRounding.lean#L19-L22

import Definitions.hex_90.hex_3b.Def_Paper_RoundingRecursion
import Definitions.hex_60.hex_07.Def_Paper_TwoTerminalRounding
import Definitions.hex_9f.hex_39.Def_Paper_BalancedRounding
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable
open Paper Paper.Hypergraph

theorem Paper.Hypergraph.rounding_volume_factor_le {φ : ℝ} (hφ : 0 < φ ∧ φ < 1) :
    φ / (1 - (1 - φ) / 2) ≤ (1 + 3 * φ) / (2 + 2 * φ) := by sorry
