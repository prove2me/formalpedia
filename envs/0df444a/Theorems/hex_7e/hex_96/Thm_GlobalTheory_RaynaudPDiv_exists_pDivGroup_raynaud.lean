-- Prove2me | Theorems.hex_7e.hex_96.Thm_GlobalTheory_RaynaudPDiv_exists_pDivGroup_raynaud
-- name    : GlobalTheory.RaynaudPDiv.exists_pDivGroup_raynaud
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:04:08.749346+00:00
-- url     : https://prove2.me/theorems/7e9654e2-b1bc-59e3-b4a4-696ca63c58a6
-- title:
--   Raynaud PDiv: exists p Div Group raynaud
-- statement:
--   The Raynaud PDiv construction uses the exists p Div Group raynaud property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L258-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L258-L291

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.KernelNoTorsion
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudPDiv

theorem GlobalTheory.RaynaudPDiv.exists_pDivGroup_raynaud : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), ∃ (G : PDivGroup p O) (e : G.Tate ≃ₗ[ℤ_[p]] P.tateGt) (l : ReciprocityTheory.ChartRestriction.G.Pdiv.LieG P.Gt ≃ G.Lie) (c : P.T →ₗ[ℤ_[p]] G.dual.Tate) (ζ : (PDivGroup.mu p O).Tate), Function.Bijective (fun a : ℤ_[p] => a • ζ) ∧ (∀ s t, PDivGroup.pairing G O s (c t) = pairT P.A P.eps (e s : P.T) t • ζ) ∧ ∀ x t, l x (PDivGroup.dlog (G := G) (c t)) = (P.al₀ t).1 x := by sorry
