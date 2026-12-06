-- Prove2me | Theorems.hex_63.hex_e0.Thm_GlobalTheory_TwistedZeta_lower_eigen
-- name    : GlobalTheory.TwistedZeta.lower_eigen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:48:26.235514+00:00
-- url     : https://prove2.me/theorems/63e0498d-1061-5cf4-9989-0313385ccb89
-- title:
--   Twisted Zeta: lower eigen
-- statement:
--   The Twisted Zeta construction uses the lower eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedDoublingIntegralTwistedPlaceEigenvecto.lean#L137-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedDoublingIntegralTwistedPlaceEigenvecto.lean#L137-L211

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
import Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasSumBilateral
import Definitions.hex_a4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerBlockCoefficientIsSphericalHeckeEigenStatement
import Definitions.hex_b5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiInvariantEigenfunctionEqMulZonalSphericalStatement
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedPlaceDoubleCosetVolumeAndDisjointStatement
import Definitions.hex_92.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralBiInvariantHasSumDoubleCoset
import Definitions.hex_6a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepChainStepMatrixCoefficientTwistedStatement
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
import Definitions.hex_fc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosetsStatement
import Definitions.hex_db.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValueStatement
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsUnramifiedHeightFunctionLowerBlockStatement
import Definitions.hex_ed.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricHeckeGenericEigenvalueMapMulStatement
import Definitions.hex_fe.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedTwistSphericalFunctionReindexStatement
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralTwistedPlaceEigenvecto
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.TwistedZeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TwistedZeta.lower_eigen : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k →
  ∀ (r l t : ℕ) (ξ μ₀ : kˣ →* ℂˣ), IsTame ξ → ¬ IsUnram ξ → IsUnram μ₀ →
  ∀ (B : Multiset ℂˣ) (α : Fin (l * t) → ℂˣ), Finset.univ.val.map α = B.map (· * ((μ₀ * ξ) ϖ)⁻¹) →
  ∀ H : GL (Fin r ⊕ Blocks l t) k → ℝ, IsHgt ϖ H →
  ∀ [MeasurableSpace (GL (Fin (l * t)) k)] (μK : Measure (GL (Fin (l * t)) k)) (ψ : GL (Fin (l * t)) k → ℂ),
  (∀ f : GL (Fin (l * t)) k → ℂ, (∀ κ ∈ KO k (Fin (l * t)), ∀ m, f (κ * m) = f m ∧ f (m * κ) = f m) →
    (∀ (s : Finset (Fin (l * t))) R, IsRepsK (torusElt k (Fin (l * t)) ϖ (indic s)) R → ∀ m,
      ∑ g ∈ R, f (m * g) = genVal (resCard k) 0 (l * t) (Finset.univ.val.map α) s.card * f m) →
    ∀ m, f m = f 1 * zonalInt μK ψ m) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin r ⊕ Blocks l t) k) V) (x : V)
    (ℓ : V →ₗ[ℂ] ℂ), IsGen π ξ ϖ B x → IsCoType π ξ ℓ → ∀ e : Fin (l * t) → ℤ,
  ℓ (π (mtor ϖ (e ∘ (blkEquiv l t).symm)) x) = (((μ₀ * ξ) ϖ : ℂˣ) : ℂ) ^ (∑ i, e i) *
    (((resCard k : ℝ) ^ (-(r : ℝ) / 2 * (sumAbs e : ℝ)) : ℝ) : ℂ) * zonalInt μK ψ (torusElt k (Fin (l * t)) ϖ e) * ℓ x := by sorry
