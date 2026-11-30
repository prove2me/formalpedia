-- Prove2me | Theorems.hex_b2.hex_97.Thm_GlobalTheory_Growth_mem_lowIdeal_of_span
-- name    : GlobalTheory.Growth.mem_lowIdeal_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:54:22.380124+00:00
-- url     : https://prove2.me/theorems/b297fd63-c057-5f3c-bb06-3e1659eb1683
-- title:
--   Growth: mem low Ideal of span
-- statement:
--   The Growth construction uses the mem low Ideal of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L259-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L259-L277

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}

theorem GlobalTheory.Growth.mem_lowIdeal_of_span (hl : 0 < nu X i) {M : ℕ} (hM : nu X i + 1 ≤ M) {ι : Type} [Fintype ι] {I : Ideal (X.O0 i)}
    (hI : idl i ≤ I) {K : Set ι} {c : ℕ} (hc : c ≤ X.l i ^ (M - nu X i - 1)) {T : Type} {y : T → Red X i M ι}
    (hy : ∀ t, ∃ W ∈ lowIdeal I K c, toRed X i M ι (toLam X i M ι W) = y t) {H : MvPolynomial ι (X.O0 i)}
    (hH : toRed X i M ι (toLam X i M ι H) ∈ Ideal.span (Set.range y)) : H ∈ lowIdeal I K c := by sorry
