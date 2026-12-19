-- Prove2me | Theorems.hex_d3.hex_29.Thm_UpperTheory_Esk_CompactSubgroupMembership_unit_scalar_mem_maximal_compact
-- name    : UpperTheory.Esk.CompactSubgroupMembership.unit_scalar_mem_maximal_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:31:37.372176+00:00
-- url     : https://prove2.me/theorems/d329627a-291f-52cd-a4a1-7290485aa989
-- title:
--   Compact Subgroup Membership: unit scalar mem maximal compact
-- statement:
--   The Compact Subgroup Membership construction uses the unit scalar mem maximal compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L157-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L157-L174

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_91.hex_15.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_IntegralTransvectionMemSlIntegersConjugateZero
import Theorems.hex_51.hex_fd.Thm_Formalism_FourierDecayAlt_P_Fr3_zc
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CompactSubgroupMembership
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.CompactSubgroupMembership.unit_scalar_mem_maximal_compact {u : (Af F)ˣ} (hu : ∀ w : Pl F, Valued.v (pLoc F w (u : Af F)) = 1) :
    zc F u ∈ K0 F ∧ ∀ t ∈ Ohat F, aff u t ∈ K0 F := by sorry
