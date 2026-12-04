-- Prove2me | Theorems.hex_77.hex_4c.Thm_GlobalTheory_T_isClopen_rowVector_orbit_compactOpen_GL
-- name    : GlobalTheory.T.isClopen_rowVector_orbit_compactOpen_GL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:51:05.695778+00:00
-- url     : https://prove2.me/theorems/774cc314-28f6-5130-a8b3-f9a8d5e5f06a
-- title:
--   T: is Clopen row Vector orbit compact Open GL
-- statement:
--   The T construction uses the is Clopen row Vector orbit compact Open GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenRowVectorOrbitCompactOpenGLStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenRowVectorOrbitCompactOpenGLStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGL
import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_d5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClopen_rowVector_orbit_compactOpen_GL : ∀ {F : Type} [NormedField F] {n : ℕ} (B : Subgroup (GL (Fin n) F)), IsCompact (B : Set (GL (Fin n) F)) → IsOpen (B : Set (GL (Fin n) F)) → ∀ r₀ : Fin n → F, r₀ ≠ 0 → IsClopen {r : Fin n → F | ∃ b ∈ B, r = r₀ ᵥ* (b : Matrix (Fin n) (Fin n) F)} := by sorry
