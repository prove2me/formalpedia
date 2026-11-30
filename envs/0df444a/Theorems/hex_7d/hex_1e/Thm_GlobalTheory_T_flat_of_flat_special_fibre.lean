-- Prove2me | Theorems.hex_7d.hex_1e.Thm_GlobalTheory_T_flat_of_flat_special_fibre
-- name    : GlobalTheory.T.flat_of_flat_special_fibre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:21:39.087891+00:00
-- url     : https://prove2.me/theorems/7d1e1ed8-5931-5f14-9632-690eeb268d56
-- title:
--   T: flat of flat special fibre
-- statement:
--   The T construction uses the flat of flat special fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatOfFlatSpecialFibreStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatOfFlatSpecialFibreStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibre
import Mathlib
import Definitions.hex_6a.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlatStatement
import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_of_flat_special_fibre : ∀ (R P Q : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing P] [CommRing Q] [Algebra R P] [Algebra R Q] [Module.Finite R P] [Module.Finite R Q] [Module.Flat R Q] (φ : P →ₐ[R] Q), (Algebra.TensorProduct.map (AlgHom.id R (IsLocalRing.ResidueField R)) φ).toRingHom.Flat → φ.toRingHom.Flat := by sorry
