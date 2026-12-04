-- Prove2me | Theorems.hex_86.hex_46.Thm_P2M_GlobalTheory_BSP_OEmod___X_e7b79f6eb2b3
-- name    : P2M_GlobalTheory_BSP_OEmod___X_e7b79f6eb2b3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:27:03.646022+00:00
-- url     : https://prove2.me/theorems/86466452-9809-57ab-821d-2e455117867d
-- title:
--   P2 M Global Theory BSP OEmod   X e7b79f6eb2b3: P2 M Global Theory BSP OEmod   X e7b79f6eb2b3
-- statement:
--   The P2 M Global Theory BSP OEmod   X e7b79f6eb2b3 construction uses the P2 M Global Theory BSP OEmod   X e7b79f6eb2b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinOEModPrimeLaurentField.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinOEModPrimeLaurentField.lean#L20-L21

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFactsStatement
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.OEmod
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} (bk : BK K)

theorem P2M_GlobalTheory_BSP_OEmod___X_e7b79f6eb2b3 : ψ bk X = algebraMap (OCb l) (Cb l) bk.flat := by sorry

alias «GlobalTheory».«BSP».«OEmod».«ψ_X» := P2M_GlobalTheory_BSP_OEmod___X_e7b79f6eb2b3
