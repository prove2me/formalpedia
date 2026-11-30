-- Prove2me | Theorems.hex_79.hex_9b.Thm_GlobalTheory_UniIndexPrime_isUnitri_glEquiv
-- name    : GlobalTheory.UniIndexPrime.isUnitri_glEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:12:09.2505+00:00
-- url     : https://prove2.me/theorems/799bae1f-d230-555e-9f29-d1019d4897aa
-- title:
--   Uni Index Prime: is Unitri gl Equiv
-- statement:
--   The Uni Index Prime construction uses the is Unitri gl Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnitriGlEquiv.lean#L58-L62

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

theorem GlobalTheory.UniIndexPrime.isUnitri_glEquiv (k : ℕ) {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (x : GL (Fin k) A) :
    IsUnitri (x : Matrix (Fin k) (Fin k) A) ↔
      IsUnitri (glEquiv k e x : Matrix (Fin k) (Fin k) B) := by sorry
