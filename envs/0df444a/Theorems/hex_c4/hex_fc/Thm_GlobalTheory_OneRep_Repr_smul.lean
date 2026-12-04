-- Prove2me | Theorems.hex_c4.hex_fc.Thm_GlobalTheory_OneRep_Repr_smul
-- name    : GlobalTheory.OneRep.Repr.smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:14.700042+00:00
-- url     : https://prove2.me/theorems/c4fcecdd-90cf-5bc8-89bc-917300ef7bff
-- title:
--   Repr: smul
-- statement:
--   The Repr construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousChiDet.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousChiDet.lean#L50-L52

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_70.hex_78.Def_Formalism_LocalToGlobal_PlaceMapInjectivity_MapPlInjective
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousChiDet
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.OneRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (χ : HChar E)
variable {μ χ}
open GlobalTheory.OneRep.Repr
variable {F F' : L2 (latticeGL E a) μ} {φ φ' : GA E a → ℂ}
omit [μ.IsMulRightInvariant]

theorem GlobalTheory.OneRep.Repr.smul (h : Repr μ χ F φ) (c : ℂ) : Repr μ χ (c • F) (c • φ) := by sorry
