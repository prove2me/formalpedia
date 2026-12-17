-- Prove2me | Theorems.hex_cc.hex_66.Thm_GlobalTheory_ArchAbBound_gram_quad_eq
-- name    : GlobalTheory.ArchAbBound.gram_quad_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:43:07.704758+00:00
-- url     : https://prove2.me/theorems/cc6649b9-4e29-5cb4-9b10-778b401bd472
-- title:
--   Arch Ab Bound: gram quad eq
-- statement:
--   The Arch Ab Bound construction uses the gram quad eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianLieBasisComparison.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianLieBasisComparison.lean#L21-L38

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreChangeOfPolarizedFieldStatement
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Definitions.hex_fb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLieBasisComparison
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchAbBound

theorem GlobalTheory.ArchAbBound.gram_quad_eq {K : Type} [Field K] {g g' n : ℕ} (h' : HermFam K (Fin g → K)) (σ : K →+* ℂ)
    (Hm : Matrix (Fin g') (Fin g') ℂ) (W : Fin g → Fin g' → ℂ)
    (hf : ∀ i j, h'.form σ (Pi.single i 1) (Pi.single j 1) = (Real.pi : ℂ) * hermForm Hm (W j) (W i))
    (x : Fin n → (Fin g → K)) (c : Fin n → ℂ) :
    star c ⬝ᵥ h'.gram σ x *ᵥ c =
      (Real.pi : ℂ) * hermForm Hm (∑ a, (∑ i, c i * σ (x i a)) • W a) (∑ a, (∑ i, c i * σ (x i a)) • W a) := by sorry
