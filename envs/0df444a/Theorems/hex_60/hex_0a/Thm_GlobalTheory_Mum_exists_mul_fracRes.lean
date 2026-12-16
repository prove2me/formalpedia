-- Prove2me | Theorems.hex_60.hex_0a.Thm_GlobalTheory_Mum_exists_mul_fracRes
-- name    : GlobalTheory.Mum.exists_mul_fracRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:05:23.052663+00:00
-- url     : https://prove2.me/theorems/600ace83-97de-567f-9ac0-5426444404b7
-- title:
--   Mum: exists mul frac Res
-- statement:
--   The Mum construction uses the exists mul frac Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericChartFunctionsFractionsSmooth.lean#L58-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericChartFunctionsFractionsSmooth.lean#L58-L83

import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_8e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementAffineSectionGenerated
import Definitions.hex_a8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericChartFunctionsFractionsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_mul_fracRes {R : Type} [CommRing R] [IsDomain R] (V : (Sp (FractionRing R)).Opens)
    (k : Γ(Sp (FractionRing R), V)) : ∃ a r : R, r ≠ 0 ∧ k * fracRes R V r = fracRes R V a := by sorry
