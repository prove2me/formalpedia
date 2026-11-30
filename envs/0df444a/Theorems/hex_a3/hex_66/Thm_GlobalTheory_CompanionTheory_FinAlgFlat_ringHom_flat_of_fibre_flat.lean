-- Prove2me | Theorems.hex_a3.hex_66.Thm_GlobalTheory_CompanionTheory_FinAlgFlat_ringHom_flat_of_fibre_flat
-- name    : GlobalTheory.CompanionTheory.FinAlgFlat.ringHom_flat_of_fibre_flat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:11.456393+00:00
-- url     : https://prove2.me/theorems/a366c305-153d-473f-a69d-7b773349e80c
-- title:
--   Fin Alg Flat: ring Hom flat of fibre flat
-- statement:
--   The Fin Alg Flat construction uses the ring Hom flat of fibre flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatOfFlatSpecialFibre.lean#L145-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatOfFlatSpecialFibre.lean#L145-L156

import Mathlib
import Definitions.hex_6a.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlatStatement
import Definitions.hex_8c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinAlgFlat

theorem GlobalTheory.CompanionTheory.FinAlgFlat.ringHom_flat_of_fibre_flat : ∀ (R P Q : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing P] [CommRing Q] [Algebra R P] [Algebra R Q]
    [Module.Finite R P] [Module.Finite R Q] [Module.Flat R Q] (φ : P →ₐ[R] Q),
    (Algebra.TensorProduct.map (AlgHom.id R (IsLocalRing.ResidueField R)) φ).toRingHom.Flat →
      φ.toRingHom.Flat := by sorry
