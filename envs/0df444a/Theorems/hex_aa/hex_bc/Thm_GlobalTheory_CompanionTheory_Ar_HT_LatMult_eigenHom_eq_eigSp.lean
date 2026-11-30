-- Prove2me | Theorems.hex_aa.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatMult_eigenHom_eq_eigSp
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatMult.eigenHom_eq_eigSp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:58.18452+00:00
-- url     : https://prove2.me/theorems/aabc4557-9ed6-43ab-88da-3200fc19bdf4
-- title:
--   Lat Mult: eigen Hom eq eig Sp
-- statement:
--   The Lat Mult construction uses the eigen Hom eq eig Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceBasisExists.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenspaceBasisExists.lean#L45-L56

import Mathlib
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Definitions.hex_4c.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceBasisExists
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatMult
open Module
variable {E : Type} [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
  (k : Type) [Field k]
variable {X k}

theorem GlobalTheory.CompanionTheory.Ar.HT.LatMult.eigenHom_eq_eigSp (τ : 𝓞 E →+* k) (σ : E →+* k) (h : σ.comp (algebraMap (𝓞 E) E) = τ) :
    GlobalTheory.Diag.eigenHom X τ = GlobalTheory.CompanionTheory.Ar.HT.eigSp (pullAct X k) σ := by sorry
