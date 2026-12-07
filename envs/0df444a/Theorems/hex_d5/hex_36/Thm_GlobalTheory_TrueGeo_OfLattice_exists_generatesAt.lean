-- Prove2me | Theorems.hex_d5.hex_36.Thm_GlobalTheory_TrueGeo_OfLattice_exists_generatesAt
-- name    : GlobalTheory.TrueGeo.OfLattice.exists_generatesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:51:07.897005+00:00
-- url     : https://prove2.me/theorems/d53624c1-87bc-5452-ac3b-5f062fc6d596
-- title:
--   Of Lattice: exists generates At
-- statement:
--   The Of Lattice construction uses the exists generates At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L281-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L281-L298

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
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
omit [NumberField F] [StarRing F]

theorem GlobalTheory.TrueGeo.OfLattice.exists_generatesAt {Y : Var F} {Δ : Y.Dv} {E α : Type} [AddCommGroup E] [Module F E] (ι : E →ₗ[F] Y.Fn)
    (h : Y.bpf Δ (Set.range ι)) (v : α → E) (hv : Submodule.span F (Set.range v) = ⊤) (x : Y.X) :
    ∃ a, Δ.GeneratesAt x (ι (v a)) := by sorry
