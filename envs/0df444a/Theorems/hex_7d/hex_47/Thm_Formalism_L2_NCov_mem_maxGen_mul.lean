-- Prove2me | Theorems.hex_7d.hex_47.Thm_Formalism_L2_NCov_mem_maxGen_mul
-- name    : Formalism.L2.NCov.mem_maxGen_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:46:59.213941+00:00
-- url     : https://prove2.me/theorems/7d47afe8-a451-4b09-9eff-95672456d49a
-- title:
--   NCov: mem max Gen mul
-- statement:
--   The NCov construction uses the mem max Gen mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAlg.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAlg.lean#L45-L48

import Mathlib
import Definitions.hex_95.hex_98.Def_Lemmata_GeneralBFactLeftLast_Pz
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.NCov
open Module Module.End
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.L2.NCov.mem_maxGen_mul {A B : End K V} (h : Commute A B) {a b : K} {x : V}
    (hA : x ∈ A.maxGenEigenspace a) (hB : x ∈ B.maxGenEigenspace b) :
    x ∈ (A * B).maxGenEigenspace (a * b) := by sorry
