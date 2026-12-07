-- Prove2me | Theorems.hex_60.hex_ee.Thm_P2M_PositivityTheory_ThKW_AutLatA_nsmul_inv_smul__94810b010436
-- name    : P2M_PositivityTheory_ThKW_AutLatA_nsmul_inv_smul__94810b010436
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:45.326486+00:00
-- url     : https://prove2.me/theorems/60ee94fa-06e8-549e-8a49-ec9271b9c83e
-- title:
--   P2 M Positivity Theory Th KW Aut Lat A nsmul inv smul  94810b010436: P2 M Positivity Theory Th KW Aut Lat A nsmul inv smul  94810b010436
-- statement:
--   The P2 M Positivity Theory Th KW Aut Lat A nsmul inv smul  94810b010436 construction uses the P2 M Positivity Theory Th KW Aut Lat A nsmul inv smul  94810b010436 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutLatA.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutLatA.lean#L98-L102

import Definitions.hex_6b.hex_30.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_FinIdemSmulOfReal
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Definitions.hex_d0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLatticeSelfDualFgFullIndex
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
import Definitions.hex_b9.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_QInertHolds
import Definitions.hex_e9.hex_02.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutLatA
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW
open PositivityTheory.ThKW.AutLatA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}

theorem P2M_PositivityTheory_ThKW_AutLatA_nsmul_inv_smul__94810b010436 {M : Type} [AddCommGroup M] [Module (AEF F E) M] {N : ℕ} (hN : 0 < N) (x : M) :
    N • (incAF F E (N : E)⁻¹ • x) = x := by sorry

alias «PositivityTheory».«ThKW».«AutLatA».«nsmul_inv_smul'» := P2M_PositivityTheory_ThKW_AutLatA_nsmul_inv_smul__94810b010436
