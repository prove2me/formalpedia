-- Prove2me | Theorems.hex_a9.hex_bd.Thm_GlobalTheory_TamOne_mem_intLoc_of_mem_locOrder
-- name    : GlobalTheory.TamOne.mem_intLoc_of_mem_locOrder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:14.733221+00:00
-- url     : https://prove2.me/theorems/a9bdb90f-244b-54ac-9bb4-06a0e9e9c8a7
-- title:
--   Tam One: mem int Loc of mem loc Order
-- statement:
--   The Tam One construction uses the mem int Loc of mem loc Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalTraceOneElement.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalTraceOneElement.lean#L19-L33

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TamOne.mem_intLoc_of_mem_locOrder (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    {z : Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E} (hz : z ∈ GlobalTheory.SelfDualGenus.locOrder v) :
    z ∈ intLoc (maximalRealSubfield E) E v := by sorry
