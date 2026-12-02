-- Prove2me | Theorems.hex_98.hex_59.Thm_P2M_GlobalTheory_OTY_nz_coeff_ne_iff__9474fc55560c
-- name    : P2M_GlobalTheory_OTY_nz_coeff_ne_iff__9474fc55560c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:48:19.438906+00:00
-- url     : https://prove2.me/theorems/985962a5-311e-5fc9-b583-675ec5892f79
-- title:
--   P2 M Global Theory OTY nz coeff ne iff  9474fc55560c: P2 M Global Theory OTY nz coeff ne iff  9474fc55560c
-- statement:
--   The P2 M Global Theory OTY nz coeff ne iff  9474fc55560c construction uses the P2 M Global Theory OTY nz coeff ne iff  9474fc55560c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2ExtensionAcrossDenseNonvanishing.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2ExtensionAcrossDenseNonvanishing.lean#L44-L46

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_82.hex_f0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatNullB
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_41.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionAcrossDenseNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OTY
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y Set
open scoped ENNReal ContDiff
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {Λ : La} {τ : ι → Y → ℂ}

theorem P2M_GlobalTheory_OTY_nz_coeff_ne_iff__9474fc55560c (hτ : A.IsSec Λ τ) {i : ι} {v : V n} (hv : v ∈ (A.chart i).target) :
    (τ i ∘ (A.chart i).symm) v ≠ 0 ↔ (A.chart i).symm v ∈ nz A τ := by sorry

alias «GlobalTheory».«OTY».«nz_coeff_ne_iff'» := P2M_GlobalTheory_OTY_nz_coeff_ne_iff__9474fc55560c
