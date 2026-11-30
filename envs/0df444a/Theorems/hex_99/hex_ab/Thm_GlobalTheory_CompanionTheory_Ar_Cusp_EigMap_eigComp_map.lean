-- Prove2me | Theorems.hex_99.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_eigComp_map
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.EigMap.eigComp_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:49:33.255953+00:00
-- url     : https://prove2.me/theorems/99abb1b0-d828-5507-91d4-7ead6c366324
-- title:
--   Eig Map: eig Comp map
-- statement:
--   The Eig Map construction uses the eig Comp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompat.lean#L64-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompat.lean#L64-L110

import Mathlib
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_64.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.EigMap
open GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.Cusp.EigMap.eigComp_map {k k' V V' O : Type} [Field k] [Field k'] [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k' V'] [CommRing O] (κ : k →+* k') (j : V →+ V') (hj : ∀ (c : k) x, j (c • x) = κ c • j x)
    (ρ : O →+* Module.End k V) (ρ' : O →+* Module.End k' V') (hρ : ∀ a x, ρ' a (j x) = j (ρ a x))
    (σ : O →+* k) (x : V) (hx : eigComp ρ σ x ≠ 0) :
    eigComp ρ' (κ.comp σ) (j x) = j (eigComp ρ σ x) := by sorry
