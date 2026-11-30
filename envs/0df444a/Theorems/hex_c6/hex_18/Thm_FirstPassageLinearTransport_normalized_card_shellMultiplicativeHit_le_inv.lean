-- Prove2me | Theorems.hex_c6.hex_18.Thm_FirstPassageLinearTransport_normalized_card_shellMultiplicativeHit_le_inv
-- name    : FirstPassageLinearTransport.normalized_card_shellMultiplicativeHit_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:45:31.65616+00:00
-- url     : https://prove2.me/theorems/c6184967-2a62-4606-b7dc-3563448607ef
-- title:
--   First Passage Linear Transport: normalized card shell Multiplicative Hit le inv
-- statement:
--   The First Passage Linear Transport construction uses the normalized card shell Multiplicative Hit le inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/OrbitCeiling.lean#L187-L191
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/OrbitCeiling.lean#L187-L191

import Definitions.hex_fb.hex_b8.Def_FirstPassageLinearTransport_NaturalDensityDescent
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.normalized_card_shellMultiplicativeHit_le_inv
    {u : ℝ} (hu : 0 < u) (M : ℕ) :
    ((shellMultiplicativeHit M u).card : ℝ) / (2 : ℝ) ^ M ≤ u⁻¹ := by sorry
