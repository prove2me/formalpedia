-- Prove2me | Theorems.hex_87.hex_57.Thm_P2M_GlobalTheory_ChainPts_Examples__frob_iter_2abc3655365b
-- name    : P2M_GlobalTheory_ChainPts_Examples__frob_iter_2abc3655365b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:24.899739+00:00
-- url     : https://prove2.me/theorems/8757e7fb-f667-54d0-9898-8a6550bf46e1
-- title:
--   P2 M Global Theory Chain Pts Examples  frob iter 2abc3655365b: P2 M Global Theory Chain Pts Examples  frob iter 2abc3655365b
-- statement:
--   The P2 M Global Theory Chain Pts Examples  frob iter 2abc3655365b construction uses the P2 M Global Theory Chain Pts Examples  frob iter 2abc3655365b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L191-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L191-L201

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
open GlobalTheory.ChainPts.Examples₂
open GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Λ : Type} [CommRing Λ] (χ : Λ →+* ℤ)
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]

theorem P2M_GlobalTheory_ChainPts_Examples__frob_iter_2abc3655365b (h : (p : Γ((fibI p (Model.base O)).subscheme, ⊤)) = 0) {M : AM (Model.base O) Λ} (hM : Sc χ M) (a : O)
    (e : M.V ≅ cokernel (smulHom (sO O) (cst O a))) (i : ℕ) (ha : a ^ p ^ i ∣ (p : O)) :
    Sc χ ((frobA p h)^[i] M) ∧ Nonempty (((frobA p h)^[i] M).V ≅ cokernel (smulHom (sO O) (cst O (a ^ p ^ i)))) := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«frob_iter» := P2M_GlobalTheory_ChainPts_Examples__frob_iter_2abc3655365b
