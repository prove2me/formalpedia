-- Prove2me | Theorems.hex_73.hex_77.Thm_GlobalTheory_UniIndexPrime_closure_eq
-- name    : GlobalTheory.UniIndexPrime.closure_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:40:02.968001+00:00
-- url     : https://prove2.me/theorems/737740eb-0dd2-4ef4-8584-60afc3a058be
-- title:
--   Uni Index Prime: closure eq
-- statement:
--   The Uni Index Prime construction uses the closure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L42-L43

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

theorem GlobalTheory.UniIndexPrime.closure_eq (k : ℕ) (A : Type) [CommRing A] :
    Subgroup.closure (upperUni k A) = uniSub k A := by sorry
