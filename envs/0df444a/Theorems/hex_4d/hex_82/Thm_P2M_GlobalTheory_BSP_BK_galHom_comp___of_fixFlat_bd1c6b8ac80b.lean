-- Prove2me | Theorems.hex_4d.hex_82.Thm_P2M_GlobalTheory_BSP_BK_galHom_comp___of_fixFlat_bd1c6b8ac80b
-- name    : P2M_GlobalTheory_BSP_BK_galHom_comp___of_fixFlat_bd1c6b8ac80b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:29.54174+00:00
-- url     : https://prove2.me/theorems/4d82f128-907b-5081-ab98-d7d76e46b685
-- title:
--   P2 M Global Theory BSP BK gal Hom comp   of fix Flat bd1c6b8ac80b: P2 M Global Theory BSP BK gal Hom comp   of fix Flat bd1c6b8ac80b
-- statement:
--   The P2 M Global Theory BSP BK gal Hom comp   of fix Flat bd1c6b8ac80b construction uses the P2 M Global Theory BSP BK gal Hom comp   of fix Flat bd1c6b8ac80b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratPeriodMatrixExistsFixedFrobeniusSolution.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StratPeriodMatrixExistsFixedFrobeniusSolution.lean#L72-L80

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_0e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratPeriodMatrixExistsFixedFrobeniusSolution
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
noncomputable section
open GlobalTheory GlobalTheory.BSP
variable {l : ℕ} [hl : Fact l.Prime]

theorem P2M_GlobalTheory_BSP_BK_galHom_comp___of_fixFlat_bd1c6b8ac80b {K : FinExt l} (bk : BK K) (g : ↥(GK K)) (hg : bk.FixFlat g) :
    (ainfHom K g).comp bk.ι = bk.ι := by sorry

alias «GlobalTheory».«BSP».«BK».«galHom_comp_ι_of_fixFlat» := P2M_GlobalTheory_BSP_BK_galHom_comp___of_fixFlat_bd1c6b8ac80b
