-- Prove2me | Theorems.hex_78.hex_e6.Thm_GlobalTheory_FormDictEx_dict_span
-- name    : GlobalTheory.FormDictEx.dict_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:11.58227+00:00
-- url     : https://prove2.me/theorems/78e6e34b-ec9c-564b-85bf-3bb8002778d1
-- title:
--   Form Dict Ex: dict span
-- statement:
--   The Form Dict Ex construction uses the dict span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDictionaryCmFieldAutomorphic.lean#L195-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDictionaryCmFieldAutomorphic.lean#L195-L333

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_b8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUnStatement
import Definitions.hex_25.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinitePartMulDefiniteUnitaryInfinitePointStatement
import Definitions.hex_2b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitaryRationalMatrixOfFirstPresentationPoStatement
import Definitions.hex_8f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNhdOneInUnitaryPrincipalCongruenceStatement
import Definitions.hex_e2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDictionaryCmFieldAutomorphic
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FormDictEx
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W] (F : FinIso L n) (ρ : Representation ℂ (GQ L n) W)
  (R : UA L n →* Module.End ℂ W)

theorem GlobalTheory.FormDictEx.dict_span [FiniteDimensional ℂ W] (hρ : ρ.IsIrreducible) (S : Submodule ℂ (GAf L n → W))
    (hS : NG.IsIrrRep ρ S) (hfin : ∀ k ∈ finU L n, R k = 1)
    (hrat : ∀ (γ : UA L n) (γQ : GQ L n) (γ₀ : GL (Fin n) L), γ.1 = ratGL L n γ₀ →
      (((γQ : GAf L n) : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) =
        (γ₀ : Matrix (Fin n) (Fin n) L).map Algebra.TensorProduct.includeLeftRingHom → R γ = ρ γQ)
    (hcont : ∀ (v : W) (μ : Module.Dual ℂ W), Continuous fun g : UA L n => μ (R g v)) :
    IsAutRepU (Submodule.span ℂ (gens F R S)) ∧
      (Submodule.span ℂ (gens F R S)).map (LinearMap.funLeft ℂ ℂ F.j) =
        Submodule.span ℂ {φ | ∃ f ∈ S, ∃ lam : Module.Dual ℂ W, φ = fun x => lam (f x)} := by sorry
