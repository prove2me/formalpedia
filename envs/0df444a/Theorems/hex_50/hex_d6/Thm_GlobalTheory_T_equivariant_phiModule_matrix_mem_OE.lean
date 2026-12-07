-- Prove2me | Theorems.hex_50.hex_d6.Thm_GlobalTheory_T_equivariant_phiModule_matrix_mem_OE
-- name    : GlobalTheory.T.equivariant_phiModule_matrix_mem_OE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:24.135252+00:00
-- url     : https://prove2.me/theorems/50d6f61d-11e1-5daf-add6-9659e1bbdc21
-- title:
--   T: equivariant phi Module matrix mem OE
-- statement:
--   The T construction uses the equivariant phi Module matrix mem OE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EquivariantPhiModuleMatrixMemOEStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EquivariantPhiModuleMatrixMemOEStatement.lean#L9-L10

import Mathlib
import Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantPhiModuleMatrixMemOE
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_8c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantPhiModuleMatrixMemOEStatement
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
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.equivariant_phiModule_matrix_mem_OE : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d d' : ℕ) (S : Strat bk d) (S' : Strat bk d') (X : Matrix (Fin d') (Fin d) (WCb l)), (∀ g : ↥(GK K), bk.FixFlat g → X.map (galW l (g : GQ l)) = X) → bk.evW bk.E ^ S.a • (S'.A.map bk.evW * X.map (frobW l)) = bk.evW bk.E ^ S'.a • (X * S.A.map bk.evW) → ∀ i j, X i j ∈ bk.OE := by sorry
