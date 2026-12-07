-- Prove2me | Theorems.hex_63.hex_b8.Thm_PositivityTheory_AdelicQuotientData_EuclideanHeightMul_euclid_vecMul_near
-- name    : PositivityTheory.AdelicQuotientData.EuclideanHeightMul.euclid_vecMul_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:57.370751+00:00
-- url     : https://prove2.me/theorems/63b866d6-9436-5f52-a012-85e26de64048
-- title:
--   Euclidean Height Mul: euclid vec Mul near
-- statement:
--   The Euclidean Height Mul construction uses the euclid vec Mul near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/EuclideanHeightMul.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/EuclideanHeightMul.lean#L27-L34

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_6a.hex_8d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_EuclideanHeightMul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.EuclideanHeightMul
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.EuclideanHeightMul.euclid_vecMul_near {F : Type*} [NormedField F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {m : ℝ}
    (hm : 0 ≤ m) (hM : ∀ i j, ‖(M - 1) i j‖ ≤ m) (z : Fin n → F) :
    Reduction.euclidNorm (z ᵥ* M) ≤ (1 + √n * (n * m)) * Reduction.euclidNorm z := by sorry
