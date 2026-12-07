-- Prove2me | Theorems.hex_d3.hex_c5.Thm_GlobalTheory_BSP_CDelta_smul_top_eq
-- name    : GlobalTheory.BSP.CDelta.smul_top_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:21:11.943616+00:00
-- url     : https://prove2.me/theorems/d3c52726-6b00-5bee-90d9-39b42bd1a14f
-- title:
--   CDelta: smul top eq
-- statement:
--   The CDelta construction uses the smul top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeltaRingStructureAdicCompletion.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDeltaRingStructureAdicCompletion.lean#L16-L17

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
import Definitions.hex_c1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureAdicCompletion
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.CDelta
variable {l : ℕ} [hl : Fact l.Prime] {L Q : Type} [CommRing L] [CommRing Q] {i : L →+* Q} {J : Ideal L}
omit hl

theorem GlobalTheory.BSP.CDelta.smul_top_eq (n : ℕ) : ((J.map i) ^ n • ⊤ : Submodule Q Q) = (J ^ n).map i := by sorry
