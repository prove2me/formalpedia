-- Prove2me | Theorems.hex_d7.hex_1b.Thm_GlobalTheory_PMon_FrameOne_fil_sum
-- name    : GlobalTheory.PMon.FrameOne.fil_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:20:00.63196+00:00
-- url     : https://prove2.me/theorems/d71b482f-d188-5ed3-9010-0e5e97588217
-- title:
--   Frame One: fil sum
-- statement:
--   The Frame One construction uses the fil sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBdRPlusFrameOfPeriodMatrix.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBdRPlusFrameOfPeriodMatrix.lean#L51-L53

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_85.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentCyclotomicEigenvectorsWeightsStatement
import Definitions.hex_bd.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBdRPlusFrameOfPeriodMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FrameOne
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.PMon.FrameOne.fil_sum {ι : Type} (s : Finset ι) {a : ℤ} (f : ι → P.R.BdR) (h : ∀ i ∈ s, f i ∈ Fil P a) :
    ∑ i ∈ s, f i ∈ Fil P a := by sorry
