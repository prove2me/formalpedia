-- Prove2me | Theorems.hex_d0.hex_0c.Thm_GlobalTheory_VanishNonEll_oTerm_prod_inv
-- name    : GlobalTheory.VanishNonEll.oTerm_prod_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:10.224891+00:00
-- url     : https://prove2.me/theorems/d00c3830-6efc-5118-af64-7c344268b722
-- title:
--   Vanish Non Ell: o Term prod inv
-- statement:
--   The Vanish Non Ell construction uses the o Term prod inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L128-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L128-L148

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCharpolyNotSeparable
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishNonEll
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]

theorem GlobalTheory.VanishNonEll.oTerm_prod_inv (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (δ₁ : G₁) (δ₂ : G₂) (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ)
    (hK₁c : IsCompact (K₁ : Set G₁)) (hK₁o : IsOpen (K₁ : Set G₁))
    (hK₂c : IsCompact (K₂ : Set G₂)) (hK₂o : IsOpen (K₂ : Set G₂))
    (hf₁ : ∀ k ∈ K₁, ∀ y, f₁ (k⁻¹ * y * MonoidHom.id G₁ k) = f₁ y)
    (hf₂ : ∀ k ∈ K₂, ∀ y, f₂ (k⁻¹ * y * MonoidHom.id G₂ k) = f₂ y)
    (hv₁ : ∀ t ∈ twCent (MonoidHom.id G₁) δ₁, vol (twCent (MonoidHom.id G₁) δ₁ ⊓ K₁)
      ((twCent (MonoidHom.id G₁) δ₁ ⊓ K₁).map (MulAut.conj t).toMonoidHom) = 1)
    (hv₂ : ∀ t ∈ twCent (MonoidHom.id G₂) δ₂, vol (twCent (MonoidHom.id G₂) δ₂ ⊓ K₂)
      ((twCent (MonoidHom.id G₂) δ₂ ⊓ K₂).map (MulAut.conj t).toMonoidHom) = 1) :
    ∀ t ∈ twCent (MonoidHom.id (G₁ × G₂)) (δ₁, δ₂), ∀ k ∈ K₁.prod K₂, ∀ x,
      oTerm (MonoidHom.id (G₁ × G₂)) (K₁.prod K₂) (twCent (MonoidHom.id (G₁ × G₂)) (δ₁, δ₂) ⊓ K₁.prod K₂) (δ₁, δ₂)
          (fun w => f₁ w.1 * f₂ w.2) (t * x * k) =
        oTerm (MonoidHom.id (G₁ × G₂)) (K₁.prod K₂) (twCent (MonoidHom.id (G₁ × G₂)) (δ₁, δ₂) ⊓ K₁.prod K₂) (δ₁, δ₂)
          (fun w => f₁ w.1 * f₂ w.2) x := by sorry
