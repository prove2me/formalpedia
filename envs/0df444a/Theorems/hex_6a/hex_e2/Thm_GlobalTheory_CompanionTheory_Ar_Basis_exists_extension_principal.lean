-- Prove2me | Theorems.hex_6a.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_extension_principal
-- name    : GlobalTheory.CompanionTheory.Ar.Basis.exists_extension_principal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:05.061955+00:00
-- url     : https://prove2.me/theorems/6ae28493-1624-44fc-a8d3-b96ef92c0525
-- title:
--   Basis: exists extension principal
-- statement:
--   The Basis construction uses the exists extension principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L124-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L124-L150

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

theorem GlobalTheory.CompanionTheory.Ar.Basis.exists_extension_principal {ι : Type} [Fintype ι] (L : Type) [Field L] [NumberField L]
    (J : ι → Ideal (𝓞 L)) (hJ : ∀ i, J i ≠ ⊥) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (y : ι → 𝓞 L'),
      ∀ i, y i ≠ 0 ∧ (J i).map (algebraMap (𝓞 L) (𝓞 L')) = Ideal.span {y i} := by sorry
