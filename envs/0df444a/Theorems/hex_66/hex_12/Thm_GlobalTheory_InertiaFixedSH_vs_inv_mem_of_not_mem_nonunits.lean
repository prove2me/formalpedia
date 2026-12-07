-- Prove2me | Theorems.hex_66.hex_12.Thm_GlobalTheory_InertiaFixedSH_vs_inv_mem_of_not_mem_nonunits
-- name    : GlobalTheory.InertiaFixedSH.vs_inv_mem_of_not_mem_nonunits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:41:19.987922+00:00
-- url     : https://prove2.me/theorems/6612d643-04ce-5eae-b49b-960078d85d3e
-- title:
--   Inertia Fixed SH: vs inv mem of not mem nonunits
-- statement:
--   The Inertia Fixed SH construction uses the vs inv mem of not mem nonunits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaFixedFieldValuationRingStrictlyHenselian.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaFixedFieldValuationRingStrictlyHenselian.lean#L17-L22

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedFieldMaximalIdealDvdUniformizerStatement
import Definitions.hex_1e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemDivUniformizerPowStatement
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingFixedFieldInertiaStatement
import Definitions.hex_d5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldInertiaFixedIsAlgClosedStatement
import Definitions.hex_5f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedFieldValuationRingStrictlyHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.InertiaFixedSH

theorem GlobalTheory.InertiaFixedSH.vs_inv_mem_of_not_mem_nonunits {F : Type} [Field F] (A : ValuationSubring F) {x : F} (hx : x ∈ A)
    (hn : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by sorry
