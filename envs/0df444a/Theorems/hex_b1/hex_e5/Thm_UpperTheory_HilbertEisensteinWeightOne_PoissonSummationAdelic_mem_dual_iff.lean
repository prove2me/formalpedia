-- Prove2me | Theorems.hex_b1.hex_e5.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_mem_dual_iff
-- name    : UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.mem_dual_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:46:54.58506+00:00
-- url     : https://prove2.me/theorems/b1e514ca-2471-54c9-8355-2f330d6d199a
-- title:
--   Poisson Summation Adelic: mem dual iff
-- statement:
--   The Poisson Summation Adelic construction uses the mem dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PoissonSummationHolds.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PoissonSummationHolds.lean#L39-L45

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_13.hex_39.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IsProbabilityMeasureComplexPart
import Definitions.hex_3e.hex_3b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ToRHomeomorphMixedSpace
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_49.hex_50.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PoissonSummationHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_57.hex_2e.Thm_Formalism_FourierDecayAlt_P_PBC_Lat_mem_dual_iff
import Theorems.hex_32.hex_9b.Thm_Formalism_FrobeniusOrbits_Principal_mem_dual_iff
import Theorems.hex_ba.hex_82.Thm_Formalism_L2_DIV_mem_dual_iff
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_b0.hex_c9.Thm_Formalism_L2_SG_Pf_G2_mem_dual_iff
import Theorems.hex_8a.hex_e4.Thm_Formalism_L2_SG_Pf_G6_mem_dual_iff
import Theorems.hex_b9.hex_9f.Thm_Formalism_L2_SG_Pf_G7_mem_dual_iff
import Theorems.hex_a6.hex_0d.Thm_Formalism_MainNotions_BridgeLemma_mem_dual_iff
import Theorems.hex_44.hex_68.Thm_GlobalTheory_ParahoricLift_mem_dual_iff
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open NumberField.mixedEmbedding MeasureTheory GroundTheory.Global GroundTheory.Automorphic.Adele2 UpperTheory.V.Sd UpperTheory.V.Published
open scoped Matrix Classical NumberField.AdeleRing nonZeroDivisors
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.mem_dual_iff {c : HeightOneSpectrum (𝓞 F) → ℕ} (hc : {w | c w ≠ 0}.Finite) (a : Af F) :
    (∀ w, Valued.v (pLoc F w a) ≤ WithZero.exp ((c w : ℤ) + dd w)) ↔
      a ∈ idealFiniteAdeles (traceDualIdeal F (nId c)) := by sorry
