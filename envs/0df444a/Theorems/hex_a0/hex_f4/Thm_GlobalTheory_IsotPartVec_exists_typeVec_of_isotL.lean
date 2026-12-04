-- Prove2me | Theorems.hex_a0.hex_f4.Thm_GlobalTheory_IsotPartVec_exists_typeVec_of_isotL
-- name    : GlobalTheory.IsotPartVec.exists_typeVec_of_isotL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:11:26.427591+00:00
-- url     : https://prove2.me/theorems/a0f42e2c-35d8-5f4f-9af6-1765b0f8bbbe
-- title:
--   Isot Part Vec: exists type Vec of isot L
-- statement:
--   The Isot Part Vec construction uses the exists type Vec of isot L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonzeroLiftPartTypeGivesNonzeroTypeVector.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonzeroLiftPartTypeGivesNonzeroTypeVector.lean#L30-L41

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotInDetectByEqvMap
import Definitions.hex_54.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonzeroLiftPartTypeGivesNonzeroTypeVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.IsotPartVec
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI

theorem GlobalTheory.IsotPartVec.exists_typeVec_of_isotL {D : D7} {V : HSp D} {n : ℕ} {Sp : D.what₂.Tau → SPar}
    (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (P : principalLevelFrame.RowPsi V n) (M : Mult.DSModel V Sp)
    (J : Set (GA D V)) (χ : GA D V → ℂ) (e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)) (π : Formalism.L2.NG.FinTyp D.host.E n)
    (h : principalLevelFrame.isotL θ P M J χ e π ≠ ⊥) :
    ∃ x ∈ π.S, x ≠ 0 ∧ principalLevelFrame.IsTypeVec (P.ψ ⁻¹' J) (fun κ => χ (P.ψ κ)) x := by sorry
