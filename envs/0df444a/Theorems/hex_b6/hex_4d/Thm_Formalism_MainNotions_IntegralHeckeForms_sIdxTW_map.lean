-- Prove2me | Theorems.hex_b6.hex_4d.Thm_Formalism_MainNotions_IntegralHeckeForms_sIdxTW_map
-- name    : Formalism.MainNotions.IntegralHeckeForms.sIdxTW_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:10:15.842669+00:00
-- url     : https://prove2.me/theorems/b64d3e88-3131-4db6-8210-a91567f7848b
-- title:
--   Integral Hecke Forms: s Idx TW map
-- statement:
--   The Integral Hecke Forms construction uses the s Idx TW map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L815-L819
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L815-L819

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
open Formalism.IrreducibleCountingLemmas

theorem Formalism.MainNotions.IntegralHeckeForms.sIdxTW_map {R U₁ U₂ : Type} [CommRing R] [AddCommGroup U₁] [Module R U₁] [AddCommGroup U₂]
    [Module R U₂] (f : U₁ →ₗ[R] U₂) (hf : Function.Injective f) (M N' : Submodule R U₁) :
    TW.sIdx (M.map f) (N'.map f) = TW.sIdx M N' := by sorry
