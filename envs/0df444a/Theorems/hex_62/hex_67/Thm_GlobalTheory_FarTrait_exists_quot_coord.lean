-- Prove2me | Theorems.hex_62.hex_67.Thm_GlobalTheory_FarTrait_exists_quot_coord
-- name    : GlobalTheory.FarTrait.exists_quot_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:48:48.616991+00:00
-- url     : https://prove2.me/theorems/626758b1-e357-5b6f-9a76-8aad2baa6474
-- title:
--   Far Trait: exists quot coord
-- statement:
--   The Far Trait construction uses the exists quot coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryEtaleStalkForms.lean#L193-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryEtaleStalkForms.lean#L193-L248

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_3d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrPointBoundaryCompatible
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_a0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormBaseChangeDvrStatement
import Definitions.hex_85.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralClosureFiniteLocalCompleteMixedChar
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_29.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTrivialTorusAbelianLocus
import Definitions.hex_c9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkForms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.FarTrait
open GlobalTheory.TraitChartForm

theorem GlobalTheory.FarTrait.exists_quot_coord {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (ξ : Sp R ⟶ Z.X) (t : SAB H (Sp R)) (m : SABMap t Z.t ξ) (P : PELUnif (maximalIdeal R) t) (hR : IsCN R)
    (hT : P.TorsionIso) {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : CDvr V) (g : R →+* V)
    (hg : ¬ IsLocalHom g) (hgen : ∀ p, (jK V ≫ spMap g ≫ ξ) p ∈ Set.range Z.j) (tV : SAB H (Sp V))
    (mV : SABMap tV Z.t (spMap g ≫ ξ)) (PV : PELUnif (maximalIdeal V) tV) :
    ∃ ρ : P.D.toPre.X →ₗ[𝓞 E] PV.D.toPre.X, Function.Surjective ρ ∧
      ∀ y r r', PsiCoord P.D.toPre y r → PsiCoord PV.D.toPre (ρ y) r' → Associated (g r) r' := by sorry
