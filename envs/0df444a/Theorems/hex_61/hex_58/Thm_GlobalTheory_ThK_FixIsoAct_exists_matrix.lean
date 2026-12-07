-- Prove2me | Theorems.hex_61.hex_58.Thm_GlobalTheory_ThK_FixIsoAct_exists_matrix
-- name    : GlobalTheory.ThK.FixIsoAct.exists_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:10.967698+00:00
-- url     : https://prove2.me/theorems/6158d4e8-f4c6-526a-a8b0-5586e9407ccc
-- title:
--   Fix Iso Act: exists matrix
-- statement:
--   The Fix Iso Act construction uses the exists matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L52-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneEisensteinConstantTerm.lean#L52-L85

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_27.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneEisensteinConstantTerm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FixIsoAct
variable {A : Type} [CommRing A] (c : A →+* A)

theorem GlobalTheory.ThK.FixIsoAct.exists_matrix {n m : ℕ} (J g : Matrix (Fin n) (Fin n) A) (J₁ : Matrix (Fin m) (Fin m) A)
    (ι : Matrix (Fin n) (Fin m) A) (x y : Fin n → A) (hg : gᵀ * J * g.map c = J) (hgx : g *ᵥ x = x)
    (hxx : sq c J x x = 0) (hyx : sq c J y x = -1) (hιx : ∀ z, sq c J (ι *ᵥ z) x = 0)
    (hxι : ∀ z, sq c J x (ι *ᵥ z) = 0) (hJ₁ : ιᵀ * J * ι.map c = J₁)
    (hdec : ∀ v : Fin n → A, ∃ (α β : A) (z : Fin m → A), v = α • x + β • y + ι *ᵥ z) :
    ∃ h : Matrix (Fin m) (Fin m) A, hᵀ * J₁ * h.map c = J₁ ∧
      ∀ z : Fin m → A, ∃ a : A, g *ᵥ (ι *ᵥ z) = a • x + ι *ᵥ (h *ᵥ z) := by sorry
