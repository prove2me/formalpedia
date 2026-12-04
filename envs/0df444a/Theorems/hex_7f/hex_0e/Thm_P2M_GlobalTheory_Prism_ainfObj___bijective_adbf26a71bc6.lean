-- Prove2me | Theorems.hex_7f.hex_0e.Thm_P2M_GlobalTheory_Prism_ainfObj___bijective_adbf26a71bc6
-- name    : P2M_GlobalTheory_Prism_ainfObj___bijective_adbf26a71bc6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:16.337481+00:00
-- url     : https://prove2.me/theorems/7f0e0b89-f38d-5b13-88ac-fb0a6b10a06c
-- title:
--   P2 M Global Theory Prism ainf Obj   bijective adbf26a71bc6: P2 M Global Theory Prism ainf Obj   bijective adbf26a71bc6
-- statement:
--   The P2 M Global Theory Prism ainf Obj   bijective adbf26a71bc6 construction uses the P2 M Global Theory Prism ainf Obj   bijective adbf26a71bc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormLeOneOfMemOL.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormLeOneOfMemOL.lean#L194-L195

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]

theorem P2M_GlobalTheory_Prism_ainfObj___bijective_adbf26a71bc6 (K : FinExt l) : Function.Bijective (ainfObj K).D.φ := by sorry

alias «GlobalTheory».«Prism».«ainfObj_φ_bijective» := P2M_GlobalTheory_Prism_ainfObj___bijective_adbf26a71bc6
