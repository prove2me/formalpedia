-- Prove2me | Theorems.hex_b1.hex_9b.Thm_GlobalTheory_ChainDesc_exists_preChain_kerMatch
-- name    : GlobalTheory.ChainDesc.exists_preChain_kerMatch
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:15:18.285151+00:00
-- url     : https://prove2.me/theorems/b19bd75f-a1a9-5864-ad2f-b2b073de9e95
-- title:
--   Chain Desc: exists pre Chain ker Match
-- statement:
--   The Chain Desc construction uses the exists pre Chain ker Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsNormalModelVectorBundle.lean#L225-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsNormalModelVectorBundle.lean#L225-L266

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFamilyFiniteLocallyFreeStatement
import Definitions.hex_e2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionField
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfPStatement
import Definitions.hex_17.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherentStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueLieDifferentialsStatement
import Definitions.hex_33.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverAdditiveStatement
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverFreeModuleStatement
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExactStatement
import Definitions.hex_e0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverQuotientStatement
import Definitions.hex_0e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuotientModuleStatement
import Definitions.hex_83.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPUniqueStatement
import Definitions.hex_77.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueBelowLengthStatement
import Definitions.hex_be.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibreStatement
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointFactorsAffineCoverStatement
import Definitions.hex_6b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverUniqueStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverCompatStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_80.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFiniteRelationsAffineOpenStatement
import Definitions.hex_72.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanBoundedDenominatorsStatement
import Definitions.hex_55.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverCompatStatement
import Definitions.hex_45.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditiveStatement
import Definitions.hex_6b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverUniqueStatement
import Definitions.hex_25.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundle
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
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

theorem GlobalTheory.ChainDesc.exists_preChain_kerMatch : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] [Module.Finite ℤ Λ] (h o r r' : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (C : ChainsBp p h o Lie Om π γ), GlobalTheory.IsNormalScheme B.X → IsAdd Lie → IsAdd Om → GlobalTheory.VB.IsVB Lie.V r → GlobalTheory.VB.IsVB Om.V r' → IsRootOfP p π (p - 1) → (∀ k ≤ o, IsRootOfP p (γ k) (p ^ (k + 1))) → IsSys C M → ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (P : PreChain p o ((pullA f.f).obj Lie) ((pullA f.f).obj Om) (f.f.appTop π)), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ KerMatch C f.f P.j.hom P.ρ.hom := by sorry
