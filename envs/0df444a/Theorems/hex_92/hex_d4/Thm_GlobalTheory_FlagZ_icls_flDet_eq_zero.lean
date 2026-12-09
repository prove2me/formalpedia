-- Prove2me | Theorems.hex_92.hex_d4.Thm_GlobalTheory_FlagZ_icls_flDet_eq_zero
-- name    : GlobalTheory.FlagZ.icls_flDet_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T17:50:53.462486+00:00
-- url     : https://prove2.me/theorems/92d44820-94e3-521f-8335-2fc60432cc19
-- title:
--   Flag Z: icls fl Det eq zero
-- statement:
--   The Flag Z construction uses the icls fl Det eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLineShiftCoordinate.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLineShiftCoordinate.lean#L24-L27

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLineShiftCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagZ

theorem GlobalTheory.FlagZ.icls_flDet_eq_zero {ι : Type} [Fintype ι] {N : ℕ} (τ : ι) (l : Fin (N + 1)) (hl : plDim N l = 0) :
    (flDet (ι := ι) (N := N) τ l).icls = 0 := by sorry
