-- Prove2me | Theorems.hex_b7.hex_d3.Thm_P2M_GlobalTheory_PMon_actC_apply_eq__C_be92105f974e
-- name    : P2M_GlobalTheory_PMon_actC_apply_eq__C_be92105f974e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:33.522981+00:00
-- url     : https://prove2.me/theorems/b7d3bc6d-4cb9-5a7c-8e99-aa319bb80a87
-- title:
--   P2 M Global Theory PMon act C apply eq  C be92105f974e: P2 M Global Theory PMon act C apply eq  C be92105f974e
-- statement:
--   The P2 M Global Theory PMon act C apply eq  C be92105f974e construction uses the P2 M Global Theory PMon act C apply eq  C be92105f974e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentCyclotomicEigenvectorsWeights.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentCyclotomicEigenvectorsWeights.lean#L12-L19

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PowLtFirstRadius
import Definitions.hex_d6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsTwist
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_2f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentCyclotomicEigenvectorsWeights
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
open GlobalTheory GlobalTheory.PMon

theorem P2M_GlobalTheory_PMon_actC_apply_eq__C_be92105f974e {l : ℕ} [Fact l.Prime] (g : GQ l) (y : ℂ_[l]) :
    GlobalTheory.Cyc.Model.actC g y = Formalism.Per.σC g y := by sorry

alias «GlobalTheory».«PMon».«actC_apply_eq_σC» := P2M_GlobalTheory_PMon_actC_apply_eq__C_be92105f974e
