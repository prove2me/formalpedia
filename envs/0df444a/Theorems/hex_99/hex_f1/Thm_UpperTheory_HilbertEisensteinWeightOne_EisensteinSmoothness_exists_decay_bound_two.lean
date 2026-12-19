-- Prove2me | Theorems.hex_99.hex_f1.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_exists_decay_bound_two
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.exists_decay_bound_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:33:17.191507+00:00
-- url     : https://prove2.me/theorems/99f16839-8b31-56d7-87e2-85605a140bbc
-- title:
--   Eisenstein Smoothness: exists decay bound two
-- statement:
--   The Eisenstein Smoothness construction uses the exists decay bound two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ExistsDecayBoundTwo.lean#L173-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ExistsDecayBoundTwo.lean#L173-L241

import Mathlib
import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_0c.hex_86.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ExistsDecayBoundTwo
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open NumberField.mixedEmbedding
open scoped nonZeroDivisors Classical
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.exists_decay_bound_two (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    {C : Set (Ideles F)} (hC : IsCompact C) (d : 𝓞 F) (hd : d ≠ 0) (r : ℕ) :
    ∃ (k : ℕ) (U : (Fin 2 → F) → ℝ), Summable U ∧ ∀ a ∈ C, ∀ T : {x : ℝ // 0 < x}, 1 ≤ (T : ℝ) →
      ∀ ξ : Fin 2 → F, ξ ≠ 0 → (∀ i, ∃ s : 𝓞 F, (d : F) * ξ i = s) →
      ((1 + ‖fun i => UpperTheory.V.TR.pInf F (((moduleSection (w0 F) T * a : Ideles F) : Ad F) *
          algebraMap F (Ad F) (ξ i))‖) ^ k)⁻¹ ≤ ((T : ℝ) ^ r)⁻¹ * U ξ := by sorry
