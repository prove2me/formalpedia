-- Prove2me | Theorems.hex_a2.hex_4e.Thm_GlobalTheory_PointDer_dualHom_snd
-- name    : GlobalTheory.PointDer.dualHom_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:59:59.131605+00:00
-- url     : https://prove2.me/theorems/a24e05c4-26c3-5ce6-804c-add0179919f2
-- title:
--   Point Der: dual Hom snd
-- statement:
--   The Point Der construction uses the dual Hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointDerivationAffineOpenEqFderivEtaleChart.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointDerivationAffineOpenEqFderivEtaleChart.lean#L29-L31

import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_58.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDerivationAffineOpenEqFderivEtaleChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PointDer
open CxPts
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)

theorem GlobalTheory.PointDer.dualHom_snd {A : Type} [CommRing A] (e : A →+* ℂ) (D : A →+ ℂ)
    (hm : ∀ f f', D (f * f') = e f * D f' + e f' * D f) (f : A) : (dualHom e D hm f).snd = D f := by sorry
