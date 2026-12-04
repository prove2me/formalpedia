-- Prove2me | Theorems.hex_d0.hex_ba.Thm_GlobalTheory_HodgeCoh_preimage_square
-- name    : GlobalTheory.HodgeCoh.preimage_square
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:09:38.300759+00:00
-- url     : https://prove2.me/theorems/d0baad4c-6e3b-5bed-9d64-efde811bb04a
-- title:
--   Hodge Coh: preimage square
-- statement:
--   The Hodge Coh construction uses the preimage square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L24-L26

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem GlobalTheory.HodgeCoh.preimage_square {X Y Z W : Scheme.{0}} {a : Y ⟶ Z} {b : Z ⟶ X} {c : Y ⟶ W} {d : W ⟶ X}
    (e : a ≫ b = c ≫ d) (U : X.Opens) : c ⁻¹ᵁ (d ⁻¹ᵁ U) = a ⁻¹ᵁ (b ⁻¹ᵁ U) := by sorry
