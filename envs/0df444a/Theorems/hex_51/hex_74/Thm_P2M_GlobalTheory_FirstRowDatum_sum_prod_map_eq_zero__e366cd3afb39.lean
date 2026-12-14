-- Prove2me | Theorems.hex_51.hex_74.Thm_P2M_GlobalTheory_FirstRowDatum_sum_prod_map_eq_zero__e366cd3afb39
-- name    : P2M_GlobalTheory_FirstRowDatum_sum_prod_map_eq_zero__e366cd3afb39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:05:22.968892+00:00
-- url     : https://prove2.me/theorems/5174d0f9-cf1c-51d7-bda2-38c09ed1612f
-- title:
--   P2 M Global Theory First Row Datum sum prod map eq zero  e366cd3afb39: P2 M Global Theory First Row Datum sum prod map eq zero  e366cd3afb39
-- statement:
--   The P2 M Global Theory First Row Datum sum prod map eq zero  e366cd3afb39 construction uses the P2 M Global Theory First Row Datum sum prod map eq zero  e366cd3afb39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstColumnVectorSumFormula.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstColumnVectorSumFormula.lean#L64-L81

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowMapVUpdateZero
import Definitions.hex_ec.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShift0Model
import Definitions.hex_b0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowVertexWeilValueStatement
import Definitions.hex_cc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstColumnVectorSumFormula
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.FirstRowDatum

theorem P2M_GlobalTheory_FirstRowDatum_sum_prod_map_eq_zero__e366cd3afb39 {κ : Type} {m : ℕ} {X Y : Fin m → Type} (TX : ∀ j, (X j → ℂ) →ₗ[ℂ] (X j → ℂ))
    (TY : ∀ i, (Y i → ℂ) →ₗ[ℂ] (Y i → ℂ)) (S : Finset κ) (c : κ → ℂ) (Φ : κ → ∀ j, X j → ℂ) (Ψ : κ → ∀ i, Y i → ℂ)
    (h : ∀ (x : ∀ j, X j) (y : ∀ i, Y i), ∑ d ∈ S, c d * (∏ j, Φ d j (x j)) * ∏ i, Ψ d i (y i) = 0)
    (x : ∀ j, X j) (y : ∀ i, Y i) :
    ∑ d ∈ S, c d * (∏ j, TX j (Φ d j) (x j)) * ∏ i, TY i (Ψ d i) (y i) = 0 := by sorry

alias «GlobalTheory».«FirstRowDatum».«sum_prod_map_eq_zero₂» := P2M_GlobalTheory_FirstRowDatum_sum_prod_map_eq_zero__e366cd3afb39
