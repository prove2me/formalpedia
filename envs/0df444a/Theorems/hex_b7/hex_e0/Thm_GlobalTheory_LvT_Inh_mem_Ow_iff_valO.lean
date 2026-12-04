-- Prove2me | Theorems.hex_b7.hex_e0.Thm_GlobalTheory_LvT_Inh_mem_Ow_iff_valO
-- name    : GlobalTheory.LvT.Inh.mem_Ow_iff_valO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:16:58.283075+00:00
-- url     : https://prove2.me/theorems/b7e06cb5-7274-5596-af4f-47ae2d1c9d5f
-- title:
--   Inh: mem Ow iff val O
-- statement:
--   The Inh construction uses the mem Ow iff val O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PlacesOverConjPrimes.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PlacesOverConjPrimes.lean#L29-L30

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
open Formalism.L2.Col (conjPrime₂ PosStar hStd UF Sp)

theorem GlobalTheory.LvT.Inh.mem_Ow_iff_valO (D : D7) (w : D.what₂.places.Pl) (x : D.what₂.LL) : x ∈ Ow D w ↔ x ∈ valO (D.plEq w) := by sorry
