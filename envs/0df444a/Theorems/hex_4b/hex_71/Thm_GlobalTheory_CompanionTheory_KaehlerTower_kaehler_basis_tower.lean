-- Prove2me | Theorems.hex_4b.hex_71.Thm_GlobalTheory_CompanionTheory_KaehlerTower_kaehler_basis_tower
-- name    : GlobalTheory.CompanionTheory.KaehlerTower.kaehler_basis_tower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:33.621662+00:00
-- url     : https://prove2.me/theorems/4b7140bb-e042-4b91-96d9-4543dd9a82f1
-- title:
--   Kaehler Tower: kaehler basis tower
-- statement:
--   The Kaehler Tower construction uses the kaehler basis tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerBasisTower.lean#L63-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerBasisTower.lean#L63-L99

import Mathlib
import Definitions.hex_4d.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KaehlerTower

theorem GlobalTheory.CompanionTheory.KaehlerTower.kaehler_basis_tower : ∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Algebra.FormallySmooth S T] (e m : ℕ) (z : Fin e → S) (w : Fin m → T),
    LinearIndependent S (fun i => KaehlerDifferential.D R S (z i)) →
    Submodule.span S (Set.range fun i => KaehlerDifferential.D R S (z i)) = ⊤ →
    LinearIndependent T (fun i => KaehlerDifferential.D S T (w i)) →
    Submodule.span T (Set.range fun i => KaehlerDifferential.D S T (w i)) = ⊤ →
    LinearIndependent T (fun i => KaehlerDifferential.D R T (Fin.append (fun i => algebraMap S T (z i)) w i)) ∧
    Submodule.span T (Set.range fun i => KaehlerDifferential.D R T (Fin.append (fun i => algebraMap S T (z i)) w i)) = ⊤ := by sorry
