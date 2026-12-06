-- Prove2me | Theorems.hex_53.hex_12.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_epi_eigenMap
-- name    : GlobalTheory.CurveRootGeometry.QuotDeg.epi_eigenMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:26.518331+00:00
-- url     : https://prove2.me/theorems/5312faf3-3d88-50e7-92e5-0a0deebfb388
-- title:
--   Quot Deg: epi eigen Map
-- statement:
--   The Quot Deg construction uses the epi eigen Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L105-L113

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_08.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubDegsFreeModuleNonpos
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.QuotDeg
open GlobalTheory.QCoh (IsFiniteQC)
open scoped TensorProduct
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)]

theorem GlobalTheory.CurveRootGeometry.QuotDeg.epi_eigenMap {O ι : Type} [CommRing O] {τ : ι → (O →+* k)} (hτ : IsSplitBy τ)
    {F F' : C.Modules} {ρ : O →+* End F} {ρ' : O →+* End F'} {φ : F ⟶ F'} (h : IsEquivariant ρ ρ' φ)
    [Epi φ] (j : ι) : Epi (eigenMap (scal C (τ j)) h) := by sorry
