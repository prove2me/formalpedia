-- Prove2me | Theorems.hex_94.hex_52.Thm_P2M_GlobalTheory_CompanionTheory_LeibRes0Left_gres_prod_zero_left__2ab0fefeafa8
-- name    : P2M_GlobalTheory_CompanionTheory_LeibRes0Left_gres_prod_zero_left__2ab0fefeafa8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:40.950635+00:00
-- url     : https://prove2.me/theorems/9452320e-cf24-599d-b1f0-d2bc03d5b6c8
-- title:
--   P2 M Global Theory Companion Theory Leib Res0 Left gres prod zero left  2ab0fefeafa8: P2 M Global Theory Companion Theory Leib Res0 Left gres prod zero left  2ab0fefeafa8
-- statement:
--   The P2 M Global Theory Companion Theory Leib Res0 Left gres prod zero left  2ab0fefeafa8 construction uses the P2 M Global Theory Companion Theory Leib Res0 Left gres prod zero left  2ab0fefeafa8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictionProductRankZeroLeft.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictionProductRankZeroLeft.lean#L195-L199

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_04.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroLeft
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.BZRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibRes0Left
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_CompanionTheory_LeibRes0Left_gres_prod_zero_left__2ab0fefeafa8 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (j n : ℕ) (π₁ : GRep k 0) (π₂ : GRep k (j + 1)) (h : 0 + (j + 1) = n + 1) (h' : 0 + j = n),
    IsSmooth π₁.ρ → IsSmooth π₂.ρ → MIso (gres ((π₁.prod π₂).cast h)) (mcast h' (prodGPn π₁ (gres π₂))) := by sorry

alias «GlobalTheory».«CompanionTheory».«LeibRes0Left».«gres_prod_zero_left'» := P2M_GlobalTheory_CompanionTheory_LeibRes0Left_gres_prod_zero_left__2ab0fefeafa8
