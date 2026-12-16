-- Prove2me | Theorems.hex_7d.hex_b5.Thm_GlobalTheory_TorRef_exists_mem_range_chart
-- name    : GlobalTheory.TorRef.exists_mem_range_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:40:18.002812+00:00
-- url     : https://prove2.me/theorems/7db54bba-466f-57a1-99a8-b370ad43afc1
-- title:
--   Tor Ref: exists mem range chart
-- statement:
--   The Tor Ref construction uses the exists mem range chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationOnCoverGlues.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationOnCoverGlues.lean#L14-L30

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_59.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueEffectiveCartierStatement
import Definitions.hex_18.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfLocalAffineCoverStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersionStatement
import Definitions.hex_55.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueCoverStatement
import Definitions.hex_33.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCoverStatement
import Definitions.hex_34.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGlues
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.exists_mem_range_chart {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} {Xo : Moduli D l} {c : Coeff l} {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {a : I → 𝓞 c.F}
    {b : ∀ i, 𝓞 c.F →+* R i} {ω : ∀ i, R i →+* c.F} (Z : GMod Xo c) (C : ∀ i, Model Xo c (ω i))
    (u : ∀ i, (C i).X ⟶ Z.X) (hC : IsCover (algebraMap (𝓞 c.F) c.F) R a b ω)
    (hu : ∀ i, IsChartOf Z (C i) (a i) (b i) (u i)) : ∀ x : Z.X, ∃ i, x ∈ Set.range (u i) := by sorry
