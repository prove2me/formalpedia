-- Prove2me | Theorems.hex_96.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_transfer
-- name    : Formalism.MainNotions.IntegralHeckeForms.Idx.transfer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:58:10.911177+00:00
-- url     : https://prove2.me/theorems/969c3091-5f03-54b9-9040-fa3f81c84c96
-- title:
--   Idx: transfer
-- statement:
--   The Idx construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L425-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L425-L461

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O Ok O' Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing Ok] [IsDomain Ok] [IsDiscreteValuationRing Ok] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O Ok] [Algebra Ok O'] [Algebra O O'] [IsScalarTower O Ok O']
  [AddCommGroup Fm] [Module O Fm]

theorem Formalism.MainNotions.IntegralHeckeForms.Idx.transfer (h1 : Function.Injective (algebraMap O Ok)) [Module.Finite O Ok]
    (h2 : Function.Injective (algebraMap Ok O')) [Module.Finite Ok O'] (l : ℕ)
    {B T V : Submodule O Fm} {Tψ : Submodule Ok (Ok ⊗[O] Fm)} (hB : IsLatIn B V) (hT : IsLatIn T V)
    (hTψ : IsLatIn Tψ (V.baseChange Ok)) (e : ℝ)
    (h : Formalism.MainNotions.IntegralHeckeForms.sIdx l (B.baseChange Ok) Tψ ≤ Formalism.MainNotions.IntegralHeckeForms.sIdx l B T + e)
    {M : Submodule O' (O' ⊗[O] Fm)} (hM : IsLatIn M (V.baseChange O')) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l M (Submodule.span O'
              ((LinearMap.rTensor Fm (IsScalarTower.toAlgHom O Ok O').toLinearMap) '' (Tψ : Set (Ok ⊗[O] Fm)))) ≤
      Formalism.MainNotions.IntegralHeckeForms.sIdx l M (T.baseChange O') + e := by sorry
