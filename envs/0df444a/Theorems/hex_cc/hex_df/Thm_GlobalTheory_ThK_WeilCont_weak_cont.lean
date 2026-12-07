-- Prove2me | Theorems.hex_cc.hex_df.Thm_GlobalTheory_ThK_WeilCont_weak_cont
-- name    : GlobalTheory.ThK.WeilCont.weak_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:30.36909+00:00
-- url     : https://prove2.me/theorems/ccdf928c-0e6f-57b2-9fcc-20b0657c1ca6
-- title:
--   Weil Cont: weak cont
-- statement:
--   The Weil Cont construction uses the weak cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorContinuous.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorContinuous.lean#L75-L87

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartzStatement
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_3c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBoundedStatement
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendstoStatement
import Definitions.hex_0f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.WeilCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.WeilCont.weak_cont (B : Base F E) {a a' : ℕ} (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (hT : IsTriple B G X om om')
    (hacts : ∀ g ∈ UAt σ G.V' (evI F), ∀ f : SInf F (Fin a' × Fin (a + a')), ∃ f₁ : SInf F (Fin a' × Fin (a + a')),
      Acts (evI F) (om' (g, 1)) f f₁)
    (f : SInf F (Fin a' × Fin (a + a'))) (T : SInf F (Fin a' × Fin (a + a')) →L[ℂ] ℂ) :
    ContinuousOn (fun g => T (locOpInf (om' (g, 1)) f)) (UAt σ G.V' (evI F)) := by sorry
