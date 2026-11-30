-- Prove2me | Theorems.hex_d1.hex_56.Thm_GlobalTheory_T_ref_lower_of_fibre_input
-- name    : GlobalTheory.T.ref_lower_of_fibre_input
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:25:35.503458+00:00
-- url     : https://prove2.me/theorems/d156023a-fe2d-51ad-b585-f06f970448c8
-- title:
--   T: ref lower of fibre input
-- statement:
--   The T construction uses the ref lower of fibre input property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RefLowerOfFibreInputStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RefLowerOfFibreInputStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInput
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_ed.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInputStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ref_lower_of_fibre_input : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (j k : ℕ) (R : RootModel Ψ (j + 1 + (k + 1))), AmpleQ R.y R.A.a → FlatUnit R → FibreInput R → RefLower R := by sorry
