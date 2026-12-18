-- Prove2me | Theorems.hex_6e.hex_e2.Thm_GlobalTheory_T_chain_finite_relations_affine_open
-- name    : GlobalTheory.T.chain_finite_relations_affine_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:00:56.310571+00:00
-- url     : https://prove2.me/theorems/6ee29e6f-fb8a-501b-919e-10815e7f7851
-- title:
--   T: chain finite relations affine open
-- statement:
--   The T construction uses the chain finite relations affine open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainFiniteRelationsAffineOpenStatement.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainFiniteRelationsAffineOpenStatement.lean#L18-L19

import Mathlib
import Definitions.hex_f4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFiniteRelationsAffineOpen
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_80.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFiniteRelationsAffineOpenStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chain_finite_relations_affine_open : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (h o r r' : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (C : ChainsBp p h o Lie Om π γ), GlobalTheory.VB.IsVB Lie.V r → GlobalTheory.VB.IsVB Om.V r' → ∀ (U : AffOp B.X) (S : Set (Γ(Om.V, U.1) × (C U).L 0)), S.Finite → cstBp U π ≠ 0 → (∀ s ∈ S, (C U).ρ (1 ⊗ₜ s.1) = Submodule.Quotient.mk (Submodule.Quotient.mk s.2)) → ∃ T : Set U.Bp, T.Finite ∧ ∀ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp), IsCov f g → T ⊆ Set.range (g U) → ∃ D : ChainUp p h o Lie Om π γ f (f.f ⁻¹ᵁ U.1), IsDown C f g U S D := by sorry
