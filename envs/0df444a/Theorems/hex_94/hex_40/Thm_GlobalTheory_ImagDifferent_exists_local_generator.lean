-- Prove2me | Theorems.hex_94.hex_40.Thm_GlobalTheory_ImagDifferent_exists_local_generator
-- name    : GlobalTheory.ImagDifferent.exists_local_generator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:06:43.298004+00:00
-- url     : https://prove2.me/theorems/94406b5e-86db-5ad7-b540-c880319c37ee
-- title:
--   Imag Different: exists local generator
-- statement:
--   The Imag Different construction uses the exists local generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnit.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnit.lean#L8-L28

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.ImagDifferent

theorem GlobalTheory.ImagDifferent.exists_local_generator {R : Type} [CommRing R] [IsDedekindDomain R] (I : Ideal R)
    (hI : I ≠ ⊥) (v : HeightOneSpectrum R) :
    ∃ f ∈ I, f ≠ 0 ∧ ∃ s ∉ v.asIdeal, ∀ d ∈ I, ∃ c : R, s * d = f * c := by sorry
