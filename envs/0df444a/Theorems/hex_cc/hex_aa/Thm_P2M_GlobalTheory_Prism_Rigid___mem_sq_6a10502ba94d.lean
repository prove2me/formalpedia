-- Prove2me | Theorems.hex_cc.hex_aa.Thm_P2M_GlobalTheory_Prism_Rigid___mem_sq_6a10502ba94d
-- name    : P2M_GlobalTheory_Prism_Rigid___mem_sq_6a10502ba94d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:11.30454+00:00
-- url     : https://prove2.me/theorems/ccaa2cee-b6fa-5012-bc3d-7d977e692e5d
-- title:
--   P2 M Global Theory Prism Rigid   mem sq 6a10502ba94d: P2 M Global Theory Prism Rigid   mem sq 6a10502ba94d
-- statement:
--   The P2 M Global Theory Prism Rigid   mem sq 6a10502ba94d construction uses the P2 M Global Theory Prism Rigid   mem sq 6a10502ba94d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismHomMapIdealEq.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismHomMapIdealEq.lean#L19-L25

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

theorem P2M_GlobalTheory_Prism_Rigid___mem_sq_6a10502ba94d {l : ℕ} (hl : 0 < l) {A : Type} [CommRing A] (D : Delta l A) {m : Ideal A}
    (hlm : (l : A) ∈ m) {x : A} (hx : x ∈ m ^ 2) : D.φ x ∈ m ^ 2 := by sorry

alias «GlobalTheory».«Prism».«Rigid».«φ_mem_sq» := P2M_GlobalTheory_Prism_Rigid___mem_sq_6a10502ba94d
