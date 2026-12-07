-- Prove2me | Theorems.hex_b5.hex_a6.Thm_GlobalTheory_HeckePointIdent_exists_quot_lattice
-- name    : GlobalTheory.HeckePointIdent.exists_quot_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:31:27.561964+00:00
-- url     : https://prove2.me/theorems/b5a6f870-d90a-5625-a2e0-0b565ddf9dec
-- title:
--   Hecke Point Ident: exists quot lattice
-- statement:
--   The Hecke Point Ident construction uses the exists quot lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetFrBorOfLift.lean#L362-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetFrBorOfLift.lean#L362-L456

import Mathlib
import Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetOfSelfDual
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKerLatticeBounds
import Definitions.hex_aa.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePoint
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_0d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionTrivialOfConjugatePlaceSelfDual
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetFrBorOfLift
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G
  ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
open GlobalTheory GlobalTheory.HeckePointIdent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
set_option maxHeartbeats 800000

theorem GlobalTheory.HeckePointIdent.exists_quot_lattice {n : ℕ} (G : Matrix (Fin n) (Fin n) E) (ξ : E) (A A' : Datum H)
    (Λ : Submodule (𝓞 E) (Fin n → E)) (φ : A.La ≃ₗ[𝓞 E] Λ)
    (hE : ∀ a b, ((A.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (ξ * herm G (φ a : Fin n → E) (φ b)))
    (hsd : ∀ v : Fin n → E, (∀ y ∈ Λ, ∃ m : ℤ, Algebra.trace ℚ E (ξ * herm G v y) = m) ↔ v ∈ Λ)
    {p : ℕ} (hp : p ≠ 0) (gam : A.La →ₗ[𝓞 E] A'.La) (θ : A'.La →ₗ[𝓞 E] A.La) (hθ : ∀ a, θ (gam a) = (p ^ 2) • a)
    (hEF : ∀ a b, A.EF (θ a) (θ b) = (p : ℤ) ^ 2 * A'.EF a b) (P Q : Ideal (𝓞 E)) (N : ℕ)
    (h1 : (Ideal.span {(p : 𝓞 E)} * P) • (⊤ : Submodule (𝓞 E) A.La) ≤ LinearMap.range θ)
    (h2 : Q • LinearMap.range θ ≤ Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La))
    (h3 : Nat.card (↥(Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La)) ⧸
      (LinearMap.range θ).comap (Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La)).subtype) = N) :
    ∃ j : A'.La →ₗ[𝓞 E] (Fin n → E), Function.Injective j ∧ (∀ b, p • j b = (φ (θ b) : Fin n → E)) ∧
      (∀ a, j (gam a) = p • (φ a : Fin n → E)) ∧
      (∀ a b, ((A'.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (ξ * herm G (j a) (j b))) ∧
      P • Λ ≤ LinearMap.range j ∧ Q • LinearMap.range j ≤ Λ ∧
      (∀ v : Fin n → E, (∀ y ∈ LinearMap.range j, ∃ m : ℤ, Algebra.trace ℚ E (ξ * herm G v y) = m) ↔
        v ∈ LinearMap.range j) ∧
      (LinearMap.range j ⊓ Λ).toAddSubgroup.relIndex Λ.toAddSubgroup = N := by sorry
