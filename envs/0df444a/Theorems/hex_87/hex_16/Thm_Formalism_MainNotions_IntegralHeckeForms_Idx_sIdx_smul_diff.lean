-- Prove2me | Theorems.hex_87.hex_16.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_sIdx_smul_diff
-- name    : Formalism.MainNotions.IntegralHeckeForms.Idx.sIdx_smul_diff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:56.76445+00:00
-- url     : https://prove2.me/theorems/8716cd22-f1b6-4646-8e7d-3d32b0bba1e2
-- title:
--   Idx: s Idx smul diff
-- statement:
--   The Idx construction uses the s Idx smul diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L509-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L509-L526

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open Formalism.MainNotions.IntegralHeckeForms.Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]

theorem Formalism.MainNotions.IntegralHeckeForms.Idx.sIdx_smul_diff (l : ℕ) {M N₁ N₂ V : Submodule R W} (hM : IsLatIn M V) (h₁ : IsLatIn N₁ V)
    (h₂ : IsLatIn N₂ V) {c : R} (hc : c ≠ 0)
    (hinj : Function.Injective (c • (LinearMap.id : W →ₗ[R] W))) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l M (N₁.map (c • (LinearMap.id : W →ₗ[R] W))) -
              Formalism.MainNotions.IntegralHeckeForms.sIdx l M (N₂.map (c • (LinearMap.id : W →ₗ[R] W))) =
      Formalism.MainNotions.IntegralHeckeForms.sIdx l M N₁ - Formalism.MainNotions.IntegralHeckeForms.sIdx l M N₂ := by sorry
