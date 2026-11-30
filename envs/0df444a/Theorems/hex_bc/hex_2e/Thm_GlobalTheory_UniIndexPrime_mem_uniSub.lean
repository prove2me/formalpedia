-- Prove2me | Theorems.hex_bc.hex_2e.Thm_GlobalTheory_UniIndexPrime_mem_uniSub
-- name    : GlobalTheory.UniIndexPrime.mem_uniSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:01:53.188052+00:00
-- url     : https://prove2.me/theorems/bc2e257a-f647-4611-9462-c37eac4712ff
-- title:
--   Uni Index Prime: mem uni Sub
-- statement:
--   The Uni Index Prime construction uses the mem uni Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L45-L48

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.UniIndexPrime

theorem GlobalTheory.UniIndexPrime.mem_uniSub {k : ℕ} {A : Type} [CommRing A] (x : GL (Fin k) A) :
    x ∈ uniSub k A ↔ IsUnitri (x : Matrix (Fin k) (Fin k) A) := by sorry
