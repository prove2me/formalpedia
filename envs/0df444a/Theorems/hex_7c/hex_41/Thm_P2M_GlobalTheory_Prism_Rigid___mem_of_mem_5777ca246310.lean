-- Prove2me | Theorems.hex_7c.hex_41.Thm_P2M_GlobalTheory_Prism_Rigid___mem_of_mem_5777ca246310
-- name    : P2M_GlobalTheory_Prism_Rigid___mem_of_mem_5777ca246310
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:11.712433+00:00
-- url     : https://prove2.me/theorems/7c410fc0-840a-5b2c-9195-0c6d4ff2a398
-- title:
--   P2 M Global Theory Prism Rigid   mem of mem 5777ca246310: P2 M Global Theory Prism Rigid   mem of mem 5777ca246310
-- statement:
--   The P2 M Global Theory Prism Rigid   mem of mem 5777ca246310 construction uses the P2 M Global Theory Prism Rigid   mem of mem 5777ca246310 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismHomMapIdealEq.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismHomMapIdealEq.lean#L14-L17

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvertibleIdealEqOfNotLeMaximalMulStatement
import Definitions.hex_10.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNotMemSqAndDeltaNotMemStatement
import Definitions.hex_b3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismHomMapIdealEq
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
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.Rigid

theorem P2M_GlobalTheory_Prism_Rigid___mem_of_mem_5777ca246310 {l : ℕ} (hl : 0 < l) {A : Type} [CommRing A] (D : Delta l A) {m : Ideal A}
    (hlm : (l : A) ∈ m) {x : A} (hx : x ∈ m) : D.φ x ∈ m := by sorry

alias «GlobalTheory».«Prism».«Rigid».«φ_mem_of_mem» := P2M_GlobalTheory_Prism_Rigid___mem_of_mem_5777ca246310
