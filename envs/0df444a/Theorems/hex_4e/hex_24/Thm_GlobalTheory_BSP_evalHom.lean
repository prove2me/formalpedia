-- Prove2me | Theorems.hex_4e.hex_24.Thm_GlobalTheory_BSP_evalHom
-- name    : GlobalTheory.BSP.evalHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:39:09.039837+00:00
-- url     : https://prove2.me/theorems/4e2426e7-d18d-5774-bb4b-5c9b008cec59
-- title:
--   BSP: eval Hom
-- statement:
--   The BSP construction uses the eval Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsStratifiedPhiModuleHomValueMap.lean#L36-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsStratifiedPhiModuleHomValueMap.lean#L36-L89

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectivePushoutOfPrismCoverStatement
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleHomValueMap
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.evalHom : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d d' : ℕ) (S : Strat bk d) (S' : Strat bk d')
    (Y : Matrix (Fin d') (Fin d) bk.S), IsStratHom S S' Y → ∀ (B : Obj l ↥(OL K)) (N : Type) [AddCommGroup N]
    [Module B.A N] (N' : Type) [AddCommGroup N'] [Module B.A N'] (V : Eval S B N) (V' : Eval S' B N'),
    ∃ w : N →ₗ[B.A] N', ∀ (Q : Obj l ↥(OL K)) (a : Hom B Q) (g : Hom bk.prism Q) (x : N),
      V'.v a g (w x) = (Y.map (BK.hf g)).mulVec (V.v a g x) := by sorry
