-- Prove2me | Theorems.hex_4f.hex_b5.Thm_GlobalTheory_ChainDesc_latOf_eq_comap_of_span
-- name    : GlobalTheory.ChainDesc.latOf_eq_comap_of_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:36:36.684919+00:00
-- url     : https://prove2.me/theorems/4fb5a050-8ab7-5b19-96a7-723dd1dd23cd
-- title:
--   Chain Desc: lat Of eq comap of span
-- statement:
--   The Chain Desc construction uses the lat Of eq comap of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanBoundedDenominators.lean#L100-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanBoundedDenominators.lean#L100-L119

import Mathlib
import Definitions.hex_6c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMapMemSpanIntegralClosure
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanBoundedDenominators
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc

theorem GlobalTheory.ChainDesc.latOf_eq_comap_of_span : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp), IsCov f g → ∀ (h : ℕ) (E : B'.X.Modules) (ι : E ⟶ freeModule B'.X (Fin h)), GlobalTheory.VB.IsVB E h → Mono ι → ∀ (U : AffOp B.X) (L : Submodule U.Bp (Fin h → U.Bp)) (c : U.Bp), c ≠ 0 → (∀ x : Fin h → U.Bp, c • x ∈ L) → L = Submodule.span U.Bp (piMap (g U) (Fin h) '' (latOf ι (f.f ⁻¹ᵁ U.1) : Set _)) → latOf ι (f.f ⁻¹ᵁ U.1) = L.comap (piMap (g U) (Fin h)) := by sorry
