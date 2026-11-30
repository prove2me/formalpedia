-- Prove2me | Theorems.hex_82.hex_64.Thm_GlobalTheory_T_module_flat_of_flat_and_fibre_flat
-- name    : GlobalTheory.T.module_flat_of_flat_and_fibre_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:04:41.41608+00:00
-- url     : https://prove2.me/theorems/82646b96-36a8-5070-b4ba-bb209955a2f3
-- title:
--   T: module flat of flat and fibre flat
-- statement:
--   The T construction uses the module flat of flat and fibre flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModuleFlatOfFlatAndFibreFlatStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModuleFlatOfFlatAndFibreFlatStatement.lean#L6-L7

import Mathlib
import Definitions.hex_69.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlat
import Mathlib
import Definitions.hex_6a.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlatStatement
import Theorems.hex_cd.hex_e5.Thm_GlobalTheory_CompanionTheory_Relay_module_flat_of_flat_and_fibre_flat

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

theorem GlobalTheory.T.module_flat_of_flat_and_fibre_flat : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [IsLocalRing R] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing R] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [IsLocalHom (algebraMap R A)] [IsLocalHom (algebraMap A B)], Module.Flat R B → (Algebra.TensorProduct.map (AlgHom.id R (IsLocalRing.ResidueField R)) (IsScalarTower.toAlgHom R A B)).toRingHom.Flat → Module.Flat A B := by sorry
