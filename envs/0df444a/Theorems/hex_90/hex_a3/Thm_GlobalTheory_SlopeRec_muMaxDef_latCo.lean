-- Prove2me | Theorems.hex_90.hex_a3.Thm_GlobalTheory_SlopeRec_muMaxDef_latCo
-- name    : GlobalTheory.SlopeRec.muMaxDef_latCo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:57:07.55172+00:00
-- url     : https://prove2.me/theorems/90a3f282-9073-591f-8926-5ae9ccc5cba6
-- title:
--   Slope Rec: mu Max Def lat Co
-- statement:
--   The Slope Rec construction uses the mu Max Def lat Co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonnegOfMemCStarSet.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonnegOfMemCStarSet.lean#L148-L160

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField IsDedekindDomain Module GlobalTheory.AllWt GlobalTheory.CompHt Formalism.HN Formalism.HermitianLatticesTheory
open scoped ENNReal
variable {K V W : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (N : (K →+* ℂ) → V → ℝ) (N' : (K →+* ℂ) → W → ℝ)
variable {N N'}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
variable [StarRing K]

theorem GlobalTheory.SlopeRec.muMaxDef_latCo (h : HasGram N) {L : Submodule (𝓞 K) V} (hL : L.FG) (h0 : L ≠ ⊥) :
    muMaxDef (Pi.basisFun K (Fin (cDim N))) (frameCo N) (latCo N L) = slopeMax_sq N L := by sorry
