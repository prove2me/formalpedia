-- Prove2me | Theorems.hex_cd.hex_83.Thm_GlobalTheory_T_modulus_trivial_on_levi_compact
-- name    : GlobalTheory.T.modulus_trivial_on_levi_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:47:47.860427+00:00
-- url     : https://prove2.me/theorems/cd836cb6-d471-5c1c-971d-df20cd1ca76f
-- title:
--   T: modulus trivial on levi compact
-- statement:
--   The T construction uses the modulus trivial on levi compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusTrivialOnLeviCompactStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusTrivialOnLeviCompactStatement.lean#L6-L7

import Mathlib
import Definitions.hex_09.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusTrivialOnLeviCompact
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_8d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusTrivialOnLeviCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modulus_trivial_on_levi_compact : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsCompact (J : Set (GL (Fin N) k)) → ∀ x ∈ KM k N J d hd, deltaHalf k (Bl d) x = 1 := by sorry
