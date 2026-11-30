-- Prove2me | Theorems.hex_a5.hex_a4.Thm_GlobalTheory_T_eigen_component_map_compat
-- name    : GlobalTheory.T.eigen_component_map_compat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:48:55.060211+00:00
-- url     : https://prove2.me/theorems/a5a4f540-467c-572a-b96c-28f2d1e2d3d8
-- title:
--   T: eigen component map compat
-- statement:
--   The T construction uses the eigen component map compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_64.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompat
import Mathlib
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigen_component_map_compat : ∀ (k k' V V' O : Type) [Field k] [Field k'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k' V'] [CommRing O] (κ : k →+* k') (j : V →+ V'), (∀ (c : k) x, j (c • x) = κ c • j x) → ∀ (ρ : O →+* Module.End k V) (ρ' : O →+* Module.End k' V'), (∀ a x, ρ' a (j x) = j (ρ a x)) → ∀ (σ : O →+* k) (x : V), eigComp ρ σ x ≠ 0 → eigComp ρ' (κ.comp σ) (j x) = j (eigComp ρ σ x) := by sorry
