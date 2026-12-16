-- Prove2me | Theorems.hex_89.hex_47.Thm_GlobalTheory_Mum_isUnit_fracRes
-- name    : GlobalTheory.Mum.isUnit_fracRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:13:02.519187+00:00
-- url     : https://prove2.me/theorems/89472508-e714-5b90-aa1b-7a311b3e876a
-- title:
--   Mum: is Unit frac Res
-- statement:
--   The Mum construction uses the is Unit frac Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericChartFunctionsFractionsSmooth.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericChartFunctionsFractionsSmooth.lean#L51-L56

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

theorem GlobalTheory.Mum.isUnit_fracRes {R : Type} [CommRing R] [IsDomain R] (V : (Sp (FractionRing R)).Opens) {r : R} (hr : r ≠ 0) :
    IsUnit (fracRes R V r) := by sorry
