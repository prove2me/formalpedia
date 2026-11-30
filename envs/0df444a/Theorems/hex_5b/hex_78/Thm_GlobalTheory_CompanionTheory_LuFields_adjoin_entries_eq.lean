-- Prove2me | Theorems.hex_5b.hex_78.Thm_GlobalTheory_CompanionTheory_LuFields_adjoin_entries_eq
-- name    : GlobalTheory.CompanionTheory.LuFields.adjoin_entries_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:32.757816+00:00
-- url     : https://prove2.me/theorems/5b78921e-9e0e-4f7a-afc5-9afff901032d
-- title:
--   Lu Fields: adjoin entries eq
-- statement:
--   The Lu Fields construction uses the adjoin entries eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LuFactorsGenerateSameField.lean#L66-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LuFactorsGenerateSameField.lean#L66-L123

import Mathlib
import Definitions.hex_1d.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuFactorsGenerateSameField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LuFields
open Matrix

theorem GlobalTheory.CompanionTheory.LuFields.adjoin_entries_eq (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K) (u v w : Matrix (Fin n) (Fin n) L) (hA : A.det ≠ 0)
    (hu1 : ∀ k, u k k = 1) (hu0 : ∀ l k, l < k → u l k = 0)
    (hv1 : ∀ k, v k k = 1) (hv0 : ∀ l k, l < k → v l k = 0)
    (hw0 : ∀ l k, k < l → w l k = 0) (hwd : ∀ k, w k k ≠ 0)
    (h : A.map (algebraMap K L) * u = v * w) :
    IntermediateField.adjoin K (Set.range fun p : Fin n × Fin n => u p.1 p.2) =
      IntermediateField.adjoin K (Set.range fun p : Fin n × Fin n => v p.1 p.2) := by sorry
