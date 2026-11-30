-- Prove2me | Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
-- name    : GlobalTheory.Published.SvN.Splits.comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:20:29.020693+00:00
-- url     : https://prove2.me/theorems/8cdc3004-8cca-4e94-876e-4a990df222dc
-- title:
--   Splits: comp
-- statement:
--   The Splits construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/PlaneFormNondegenerate.lean#L134-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/PlaneFormNondegenerate.lean#L134-L143

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfPowClose
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_PlaneFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.SvN
variable {W M : Type} [AddCommGroup W] [AddCommGroup M] [Module ℂ M]
variable {c : W → W → ℂ}
variable {ρ : W → Module.End ℂ M}
variable {A : AddSubgroup W} {α : W → ℂ}

theorem GlobalTheory.Published.SvN.Splits.comp (hρ : Ops c ρ) (hα : Splits c A α) {a b : W} (ha : a ∈ A) (hb : b ∈ A) (m : M) :
    (α a)⁻¹ • ρ a ((α b)⁻¹ • ρ b m) = (α (a + b))⁻¹ • ρ (a + b) m := by sorry
