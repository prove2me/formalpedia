-- Prove2me | Theorems.hex_74.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Basis_finrank_ideal
-- name    : GlobalTheory.CompanionTheory.Ar.Basis.finrank_ideal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:32.554326+00:00
-- url     : https://prove2.me/theorems/74d30f73-44d5-4843-a25d-5beb0582ff0f
-- title:
--   Basis: finrank ideal
-- statement:
--   The Basis construction uses the finrank ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L14-L26

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis

theorem GlobalTheory.CompanionTheory.Ar.Basis.finrank_ideal {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥) :
    Module.finrank R I = 1 := by sorry
