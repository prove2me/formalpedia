-- Prove2me | Theorems.hex_87.hex_b3.Thm_GlobalTheory_InertEigSat_exists_datum
-- name    : GlobalTheory.InertEigSat.exists_datum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:17.619503+00:00
-- url     : https://prove2.me/theorems/87b32f68-11ae-56cc-a8e2-dc54208b1cae
-- title:
--   Inert Eig Sat: exists datum
-- statement:
--   The Inert Eig Sat construction uses the exists datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValMulVecLe.lean#L94-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValMulVecLe.lean#L94-L152

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_7f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInertLocalDatumAtInertPlace
import Definitions.hex_9f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperator
import Definitions.hex_ff.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonal
import Definitions.hex_3d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompact
import Definitions.hex_41.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEq
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutside
import Definitions.hex_d9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonalStatement
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompactStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutsideStatement
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeEqZpowStdInertCompletionStatement
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValMulVecLe
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertEigSat

theorem GlobalTheory.InertEigSat.exists_datum {E : Type} [Field E] [NumberField E] [IsCMField E] (F : Subfield E)
    (hF : F = maximalRealSubfield E) (σ : E →ₐ[F] E) (hσ : ∀ x, σ x = IsCMField.complexConj E x) (n : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) (hw : Formalism.UG.IsInertAt F E (w.under (𝓞 F)) w)
    (τ : w.adicCompletion E →+* w.adicCompletion E) (ϖ : w.adicCompletion E)
    (hU : Formalism.UG.IsUnramInv ϖ τ (Formalism.UG.qV F (w.under (𝓞 F))))
    (hc : GlobalTheory.LFun.IsConjAt σ (rfl : w.under (𝓞 F) = _) τ) :
    ∃ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (Dv : InertDatum E n v w), NG.OverPl w v ∧
      Dv.σw = τ ∧ Dv.ϖ = ϖ ∧ Formalism.UG.qV (maximalRealSubfield E) v = Formalism.UG.qV F (w.under (𝓞 F)) ∧
      (∀ z, Dv.e (ReciprocityTheory.Aut.compAt E v (Formalism.IndefR.principalLevelFrame.tensCastR hF z)) = GlobalTheory.LFun.compAt F w z) ∧
      ∀ M : Matrix (Fin n) (Fin n) (AL E), (∀ u, u ∉ ({v} : Set _) → M.map (ReciprocityTheory.Aut.compAt E u) = 1) ↔
        ∀ u, u ≠ w.under (𝓞 F) → (M.map (Formalism.IndefR.principalLevelFrame.tensCastR hF).symm).map
          (Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F u) (AlgHom.id F E)).toRingHom = 1 := by sorry
