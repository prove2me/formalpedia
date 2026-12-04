-- Prove2me | Theorems.hex_91.hex_ef.Thm_GlobalTheory_FrameNorm_RecSup_supBdd_and_supR_eq_supN
-- name    : GlobalTheory.FrameNorm.RecSup.supBdd_and_supR_eq_supN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:06:08.676756+00:00
-- url     : https://prove2.me/theorems/91ef1995-c080-5e5d-b19f-94e0e95e3d7b
-- title:
--   Rec Sup: sup Bdd and sup R eq sup N
-- statement:
--   The Rec Sup construction uses the sup Bdd and sup R eq sup N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/SupBddAndSupREqSupN.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/SupBddAndSupREqSupN.lean#L13-L32

import Mathlib
import Definitions.hex_91.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSupA
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormSectionEqFlagDomainNorm
import Definitions.hex_96.hex_66.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormBddAboveISupEqCuspFormSupNorm
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupBddAndSupREqSupN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.FrameNorm GlobalTheory.FrameNorm.RecSup

theorem GlobalTheory.FrameNorm.RecSup.supBdd_and_supR_eq_supN : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j), ∀ (fn : ∀ σ : T.Q.c.F →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt σ) → Ix (T.Q.Dw j) → ℝ), GlobalTheory.FrameNorm.FnPin (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) (xiR D) fn → FnNe (T.Q.Xo j) T.Q.c fn ∧ (∀ (w : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j w), SupBdd (T.Q.Xo j) T.Q.c fn (wtA w) w.n F.1 ∧ ∀ sg, supR (T.Q.Xo j) T.Q.c fn sg (wtA w) w.n F.1 = (recB h.toLawsCore).supN j w sg F) ∧ ∀ (i : ℕ) (η : (recB h.toLawsCore).Cusp j (wEt D j i)), SupRLeRec h j fn i η := by sorry
