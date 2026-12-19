-- Prove2me | Theorems.hex_d4.hex_e5.Thm_UpperTheory_V_Sd_Wc_psi_apply
-- name    : UpperTheory.V.Sd.Wc.psi_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:04:45.592245+00:00
-- url     : https://prove2.me/theorems/d4e581ad-da0c-5afc-931c-37e6386944e8
-- title:
--   Wc: psi apply
-- statement:
--   The Wc construction uses the psi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CmpResplit.lean#L106-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/ShortLatticeUnitarize/CmpResplit.lean#L106-L106

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_7c.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CmpResplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_68.hex_0f.Thm_Formalism_HN_PlaceDecomposition_psi_apply
import Theorems.hex_f4.hex_54.Thm_Formalism_HermitianLattices_Ext_L3_BallC_psi_apply
import Theorems.hex_40.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_psi_apply
import Theorems.hex_15.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_psi_apply
import Theorems.hex_7a.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_apply
import Theorems.hex_55.hex_27.Thm_Formalism_MainNotions_Pf14_psi_apply
import Theorems.hex_63.hex_a2.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_apply
import Theorems.hex_68.hex_10.Thm_GlobalTheory_KS_DerMorK_psi_apply
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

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
open GlobalTheory.CuspRep UpperTheory.V.Af
open scoped Matrix NNReal
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
variable {Γ G W : Type} [Group Γ] [Group G] [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.V.Sd.Wc.psi_apply (R : Representation ℂ G W) (t : W →ₗ[ℂ] ℂ) (f : G → W) (g : G) : psi R t f g = t (R g⁻¹ (f g)) := by sorry
