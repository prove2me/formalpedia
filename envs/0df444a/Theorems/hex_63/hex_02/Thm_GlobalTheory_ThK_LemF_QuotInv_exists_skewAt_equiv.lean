-- Prove2me | Theorems.hex_63.hex_02.Thm_GlobalTheory_ThK_LemF_QuotInv_exists_skewAt_equiv
-- name    : GlobalTheory.ThK.LemF.QuotInv.exists_skewAt_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:39.45299+00:00
-- url     : https://prove2.me/theorems/6302fad1-a579-5414-b139-708c724e5606
-- title:
--   Quot Inv: exists skew At equiv
-- statement:
--   The Quot Inv construction uses the exists skew At equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarSkewScalingIdele.lean#L46-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarSkewScalingIdele.lean#L46-L103

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LemF.QuotInv.exists_skewAt_equiv (h : IsCMExt F E σ) (hσ : ∀ e, σ (σ e) = e) (v : Pl F) :
    ∃ φ : Fv F v ≃ₜ+ skewAt σ (evFin F v), ∀ (u : AF F) (a : Fv F v), (φ (evFin F v u * a)).1 = u • (φ a).1 := by sorry
