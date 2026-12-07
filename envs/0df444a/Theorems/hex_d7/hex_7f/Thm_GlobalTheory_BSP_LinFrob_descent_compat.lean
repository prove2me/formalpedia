-- Prove2me | Theorems.hex_d7.hex_7f.Thm_GlobalTheory_BSP_LinFrob_descent_compat
-- name    : GlobalTheory.BSP.LinFrob.descent_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:33:12.405204+00:00
-- url     : https://prove2.me/theorems/d77fd97f-f3a0-53f8-9c08-957836bb89d2
-- title:
--   Lin Frob: descent compat
-- statement:
--   The Lin Frob construction uses the descent compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearizedFrobeniusInvertibleUpToPow.lean#L246-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearizedFrobeniusInvertibleUpToPow.lean#L246-L274

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_fc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteProjectiveModuleElementDescentEqualizerStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LinFrob
open scoped Matrix

theorem GlobalTheory.BSP.LinFrob.descent_compat {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {d : ℕ} (S : Strat bk d)
    {C D : Obj l ↥(OL K)} (f : Hom bk.prism C) (p q : Hom C D) (c T : C.A) (hT : p.f T = q.f T)
    (hc : c * BK.hf f bk.E = T) (v : Fin d → C.A)
    (hv : (fun i => p.f (v i)) = S.ε (p.comp f) (q.comp f) *ᵥ (fun j => q.f (v j))) :
    (fun i => p.f (((T ^ (S.a + S.b) * (BK.hf f bk.E ^ S.a * c ^ S.b)) • ((S.A'.map (BK.hf f)) *ᵥ v)) i)) =
      ((S.ε (p.comp f) (q.comp f)).map D.D.φ) *ᵥ
        (fun i => q.f (((T ^ (S.a + S.b) * (BK.hf f bk.E ^ S.a * c ^ S.b)) • ((S.A'.map (BK.hf f)) *ᵥ v)) i)) := by sorry
