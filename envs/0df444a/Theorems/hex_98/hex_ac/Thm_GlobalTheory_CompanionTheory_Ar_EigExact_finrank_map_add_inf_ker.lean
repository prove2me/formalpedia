-- Prove2me | Theorems.hex_98.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_EigExact_finrank_map_add_inf_ker
-- name    : GlobalTheory.CompanionTheory.Ar.EigExact.finrank_map_add_inf_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:41:55.707935+00:00
-- url     : https://prove2.me/theorems/98ac74ca-e637-469b-94f0-0ee75a9095e8
-- title:
--   Eig Exact: finrank map add inf ker
-- statement:
--   The Eig Exact construction uses the finrank map add inf ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenDecompositionExactSequence.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenDecompositionExactSequence.lean#L68-L74

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_da.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmTypeEigenMultiplicityOfDensePrimes
import Definitions.hex_81.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenDecompositionExactSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigExact

theorem GlobalTheory.CompanionTheory.Ar.EigExact.finrank_map_add_inf_ker {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (g : V →ₗ[k] W) (S : Submodule k V) [FiniteDimensional k S] :
    Module.finrank k (S.map g) + Module.finrank k ↥(S ⊓ LinearMap.ker g) = Module.finrank k S := by sorry
