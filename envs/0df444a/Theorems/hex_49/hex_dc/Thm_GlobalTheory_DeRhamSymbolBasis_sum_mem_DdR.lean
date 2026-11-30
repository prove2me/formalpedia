-- Prove2me | Theorems.hex_49.hex_dc.Thm_GlobalTheory_DeRhamSymbolBasis_sum_mem_DdR
-- name    : GlobalTheory.DeRhamSymbolBasis.sum_mem_DdR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:10:36.780928+00:00
-- url     : https://prove2.me/theorems/49dc0bcd-b183-45b4-8d2c-c22fd486c112
-- title:
--   De Rham Symbol Basis: sum mem Dd R
-- statement:
--   The De Rham Symbol Basis construction uses the sum mem Dd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSymbolBasis.lean#L90-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSymbolBasis.lean#L90-L114

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFamilyAdaptedToSeparatedFiltration
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamTensorCoordinatesOfBasis
import Definitions.hex_8b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamInvariantsCoordinatesFinrankEq
import Definitions.hex_12.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SerreTateLinearIndependentOfWeightwise
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_d6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsTwist
import Definitions.hex_6d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSymbolBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DeRhamSymbolBasis
open GlobalTheory.DeRhamSymbol
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (J : ThetaL P AI)
omit J

theorem GlobalTheory.DeRhamSymbolBasis.sum_mem_DdR {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL] {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] (ρ : Representation LL G V) {d : ℕ} (b : Module.Basis (Fin d) Qp V) (x : Fin d → BdR)
    (hx : ∀ g : G, (Matrix.of fun i j =>
      algebraMap Qp BdR (b.repr (ρ g (b j)) i)).mulVec (fun i => PD.actdR g (x i)) = x) :
    ∑ i, b i ⊗ₜ[Qp] x i ∈ DdR PD ρ := by sorry
