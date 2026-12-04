-- Prove2me | Theorems.hex_db.hex_1c.Thm_GlobalTheory_T_norm_from_kummer_unramified_unit
-- name    : GlobalTheory.T.norm_from_kummer_unramified_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:54.493585+00:00
-- url     : https://prove2.me/theorems/db1c4612-dc97-5185-a886-c25d878fb636
-- title:
--   T: norm from kummer unramified unit
-- statement:
--   The T construction uses the norm from kummer unramified unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFromKummerUnramifiedUnitStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFromKummerUnramifiedUnitStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1e.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFromKummerUnramifiedUnit
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_6b.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFromKummerUnramifiedUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_from_kummer_unramified_unit : ∀ {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (N : ℕ), N ≠ 0 → ∀ ξ : Ω, IsPrimitiveRoot ξ (Nat.card 𝓀[K] ^ N - 1) → ∀ ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod N), IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) → (∀ g : Ω ≃ₐ[K] Ω, g ξ = ξ → ψ g = 1) → ∀ U : Kˣ, GroundTheory.LocalField.ord (U : K) = 0 → ∃ y : IntermediateField.fixedField ψ.ker, Algebra.norm K y = (U : K) := by sorry
