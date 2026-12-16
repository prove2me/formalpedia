-- Prove2me | Theorems.hex_b8.hex_8b.Thm_GlobalTheory_DegVal_exists_phiAt_pos
-- name    : GlobalTheory.DegVal.exists_phiAt_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:56:34.939964+00:00
-- url     : https://prove2.me/theorems/b88b6b85-e58a-5646-91fa-8c81ea0660ef
-- title:
--   Deg Val: exists phi At pos
-- statement:
--   The Deg Val construction uses the exists phi At pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentredPointPhiPositive.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentredPointPhiPositive.lean#L88-L92

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_a6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroStalkCompactFlagSpaceOverComponentStatement
import Definitions.hex_d4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRReadingCentredValuationStatement
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitGenericPointMemCompactFlagSpaceOpenPartStatement
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedPointOfCompactFlagSpaceOpenPartStatement
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemModelInteriorOfMemAbelianLocusPullbackStatement
import Definitions.hex_64.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionDvrFlagLiftStatement
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopePhiGroupExtensionDvrStatement
import Definitions.hex_fb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentredPointPhiPositive
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DegVal

theorem GlobalTheory.DegVal.exists_phiAt_pos : Hypotheses2 → DeepGood → Size → FlatDeg → Covers fun Fm x _ ι p i Y PP _ => ∀ (Z : Comp Y.d.Xo₂ Y.d.c₂) (TF : TorFlag Y.d.Xo₂ Y.d.c₂), ∀ y ∈ (U₀ TF.X Z : Set (Y₀ TF.X Z))ᶜ, ∀ ν, Centred y ν → ∃ φ : ℝ, 0 < φ ∧ PhiAt TF.X Z y ν φ := by sorry
