-- Prove2me | Theorems.hex_62.hex_49.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_proj_eigenMap
-- name    : GlobalTheory.CurveRootGeometry.QuotDeg.proj_eigenMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:52.562299+00:00
-- url     : https://prove2.me/theorems/6249c865-d153-589c-b368-ad876b8f69e6
-- title:
--   Quot Deg: proj eigen Map
-- statement:
--   The Quot Deg construction uses the proj eigen Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L99-L103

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

theorem GlobalTheory.CurveRootGeometry.QuotDeg.proj_eigenMap {O ι : Type} [CommRing O] [DecidableEq ι] {τ : ι → (O →+* k)} (hτ : IsSplitBy τ)
    {F F' : C.Modules} {ρ : O →+* End F} {ρ' : O →+* End F'} {φ : F ⟶ F'} (h : IsEquivariant ρ ρ' φ)
    (j : ι) : hτ.proj ρ j ≫ eigenMap (scal C (τ j)) h = φ ≫ hτ.proj ρ' j := by sorry
