-- Prove2me | Theorems.hex_58.hex_16.Thm_GlobalTheory_Mum_ThetaImm_exists_immersion
-- name    : GlobalTheory.Mum.ThetaImm.exists_immersion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:41:48.158263+00:00
-- url     : https://prove2.me/theorems/58166285-fbe2-5fda-9d06-b66a41297550
-- title:
--   Theta Imm: exists immersion
-- statement:
--   The Theta Imm construction uses the exists immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaImmersionTorusExtensionProjective.lean#L34-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaImmersionTorusExtensionProjective.lean#L34-L223

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_01.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionSmoothAffineSurjectiveFourierTerms
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatSurjectiveKernel
import Definitions.hex_5c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImmersionOfForallAffineSurjectiveAppLE
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusPt
import Definitions.hex_44.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecBGenerating
import Definitions.hex_b8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVeryAmpleBySecBZero
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitSvalIff
import Definitions.hex_7c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermPullbackRestrictEq
import Definitions.hex_93.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SvalEqSecRatioMul
import Definitions.hex_43.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubringEqTopOfWeightUnits
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaImmersionTorusExtensionProjective
import Theorems.hex_33.hex_58.Thm_GlobalTheory_ZH_GradedCharts_exists_immersion
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ThetaImm
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs

theorem GlobalTheory.Mum.ThetaImm.exists_immersion : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (Y : Ext D.toPre), ∃ (S : Finset D.toPre.X) (k₁ : ℕ), ∀ k ≥ k₁, ∃ (N : ℕ) (α : Fin (N + 1) → D.toPre.X) (b : ∀ i, D.toPre.SecB k (α i)) (τ : Fin (N + 1) → SecK D.toPre.P.L Y.q.left k) (hτ : ⨆ i, nonzeroLocus (τ i) = ⊤), (∀ i, α i ∈ S ∧ IsTermOf Y (b i) (τ i)) ∧ IsImmersion (GlobalTheory.ProjSpace.toProj Y.H.hom τ hτ) := by sorry
