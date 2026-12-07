-- Prove2me | Theorems.hex_b3.hex_d0.Thm_GlobalTheory_TrueGeo_OfLattice_iSup_lattice
-- name    : GlobalTheory.TrueGeo.OfLattice.iSup_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:52:11.467565+00:00
-- url     : https://prove2.me/theorems/b3d028cb-cbdd-5072-86d6-415ab4b4961d
-- title:
--   Of Lattice: i Sup lattice
-- statement:
--   The Of Lattice construction uses the i Sup lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L302-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L302-L326

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfLattice
variable {F : Type} [Field F] [NumberField F]
variable [StarRing F]
omit [StarRing F]

theorem GlobalTheory.TrueGeo.OfLattice.iSup_lattice {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {E α : Type} [AddCommGroup E] [Module F E]
    [Module (𝓞 F) E] [IsScalarTower (𝓞 F) F E] (ℓ : E →ₛₗ[algebraMap F (AlgebraicClosure F)] AlgebraicClosure F)
    (u : α → E) {L : Submodule (𝓞 F) E} (hL : Submodule.span (𝓞 F) (Set.range u) = L)
    (h₁ : ∀ a, ℓ (u a) ∈ e.O) (h₂ : ∃ a, e.w (ℓ (u a)) = 1) (t : AlgebraicClosure F) :
    ⨆ x : L, e.w (ℓ x * t) = e.w t := by sorry
