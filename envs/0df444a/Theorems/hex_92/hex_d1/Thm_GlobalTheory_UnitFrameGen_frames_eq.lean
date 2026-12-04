-- Prove2me | Theorems.hex_92.hex_d1.Thm_GlobalTheory_UnitFrameGen_frames_eq
-- name    : GlobalTheory.UnitFrameGen.frames_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:40:51.526347+00:00
-- url     : https://prove2.me/theorems/92d1b573-5e55-59a5-a744-4bf4bbc4e3fd
-- title:
--   Unit Frame Gen: frames eq
-- statement:
--   The Unit Frame Gen construction uses the frames eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/UnitFramesGeneratorRatioModulusOne.lean#L129-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/UnitFramesGeneratorRatioModulusOne.lean#L129-L164

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_b6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaPointsChangeLevelIsometryLinearMap
import Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSecGeneratorFibre
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi MeasureTheory
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnitFrameGen

theorem GlobalTheory.UnitFrameGen.frames_eq {g : ℕ} {ι : Type} (Λ : AddSubgroup (Fin g → ℂ))
    (hΛ : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (O : ι → Set (Fin g → ℂ)) (ho : ∀ j, IsOpen (O j))
    (hcov : ∀ z, ∃ j, z ∈ O j) (hper : ∀ j, ∀ a ∈ Λ, ∀ z ∈ O j, z + a ∈ O j)
    (fr fr' : ι → (Fin g → ℂ) → ℂ) (c : ι → ι → (Fin g → ℂ) → ℂ) (m : (Fin g → ℂ) → (Fin g → ℂ) → ℝ)
    (hd : ∀ j, DifferentiableOn ℂ (fr j) (O j)) (hd' : ∀ j, DifferentiableOn ℂ (fr' j) (O j))
    (hn : ∀ j, ∀ z ∈ O j, fr j z ≠ 0)
    (hc : ∀ j j' z, z ∈ O j → z ∈ O j' → fr j z = c j j' z * fr j' z)
    (hc' : ∀ j j' z, z ∈ O j → z ∈ O j' → fr' j z = c j j' z * fr' j' z)
    (h0 : ∀ j, 0 ∈ O j → fr' j 0 = fr j 0)
    (hm : ∀ j, ∀ a ∈ Λ, ∀ z ∈ O j, ‖fr j z‖ = m a z * ‖fr j (z + a)‖)
    (hm' : ∀ j, ∀ a ∈ Λ, ∀ z ∈ O j, ‖fr' j z‖ = m a z * ‖fr' j (z + a)‖) :
    ∀ j, ∀ z ∈ O j, fr' j z = fr j z := by sorry
