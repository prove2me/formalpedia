-- Prove2me | Theorems.hex_88.hex_ff.Thm_GlobalTheory_IdemAdj_barKHom_surjective
-- name    : GlobalTheory.IdemAdj.barKHom_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:36:12.735392+00:00
-- url     : https://prove2.me/theorems/88ffb30f-b83a-576b-8826-b7a2e2eaabd1
-- title:
--   Idem Adj: bar KHom surjective
-- statement:
--   The Idem Adj construction uses the bar KHom surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BarKHomSurjective.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BarKHomSurjective.lean#L34-L34

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.IdemAdj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.IdemAdj.barKHom_surjective : Function.Surjective (barKHom E a) := by sorry
