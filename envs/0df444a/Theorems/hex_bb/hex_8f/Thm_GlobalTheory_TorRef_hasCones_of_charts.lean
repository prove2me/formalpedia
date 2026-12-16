-- Prove2me | Theorems.hex_bb.hex_8f.Thm_GlobalTheory_TorRef_hasCones_of_charts
-- name    : GlobalTheory.TorRef.hasCones_of_charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:34:56.204506+00:00
-- url     : https://prove2.me/theorems/bb8fbffd-9090-5261-9463-a3cc36b8d512
-- title:
--   Tor Ref: has Cones of charts
-- statement:
--   The Tor Ref construction uses the has Cones of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeConditionsCoverModels.lean#L25-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeConditionsCoverModels.lean#L25-L58

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_85.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModels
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

theorem GlobalTheory.TorRef.hasCones_of_charts {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {I : Type} [Finite I] {R : I → Type} [∀ i, CommRing (R i)] {a : I → 𝓞 c.F}
    {b : ∀ i, 𝓞 c.F →+* R i} {ω : ∀ i, R i →+* c.F}
    (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ),
      (Fin m → LinearMap.BilinForm ℤ X) → Prop) (Z : GMod Xo c) (C : ∀ i, Model Xo c (ω i)) (u : ∀ i, (C i).X ⟶ Z.X)
    (hcov : IsCover (algebraMap (𝓞 c.F) c.F) R a b ω) (hch : ∀ i, IsChartOf Z (C i) (a i) (b i) (u i))
    (hC : ∀ i, HasCones Cn (C i)) : HasCones Cn Z := by sorry
