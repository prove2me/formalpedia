-- Prove2me | Theorems.hex_9c.hex_bf.Thm_GlobalTheory_UnrIdem_ge_int
-- name    : GlobalTheory.UnrIdem.ge_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:17:05.100407+00:00
-- url     : https://prove2.me/theorems/9cbf149d-c2b1-5b5b-be5b-0143d4d11cdd
-- title:
--   Unr Idem: ge int
-- statement:
--   The Unr Idem construction uses the ge int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIdempotentFrobeniusOrbitUnramified.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIdempotentFrobeniusOrbitUnramified.lean#L45-L47

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_3e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.UnrIdem
variable {C : Type} [Field C] {V : VF C}

theorem GlobalTheory.UnrIdem.ge_int {x : C} (hx : IsIntegral ℤ x) : V.Ge 0 x := by sorry
