-- Prove2me | Theorems.hex_a8.hex_d0.Thm_GlobalTheory_Growth_killCompl_mem
-- name    : GlobalTheory.Growth.killCompl_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:01:31.516174+00:00
-- url     : https://prove2.me/theorems/a8d0d73a-cb71-4587-87e1-6d257c5547a8
-- title:
--   Growth: kill Compl mem
-- statement:
--   The Growth construction uses the kill Compl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L455-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L455-L460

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

theorem GlobalTheory.Growth.killCompl_mem {O : Type} [CommRing O] {ι ι' : Type} {j : ι → ι'} (hj : Function.Injective j) {I : Ideal O}
    {K : Set ι} {c : ℕ} {F : MvPolynomial ι' O}
    (hF : ∀ m : ι →₀ ℕ, m.degree < c → (∀ q ∈ K, m q = 0) → F.coeff (m.mapDomain j) ∈ I) :
    MvPolynomial.killCompl hj F ∈ lowIdeal I K c := by sorry
