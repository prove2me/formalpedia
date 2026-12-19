-- Prove2me | Theorems.hex_8b.hex_15.Thm_GlobalTheory_Ord2_DivChain_l_ne_zero
-- name    : GlobalTheory.Ord2.DivChain.l_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T13:57:50.82649+00:00
-- url     : https://prove2.me/theorems/8b154c62-4649-56be-b502-d4bf6a26c706
-- title:
--   Div Chain: l ne zero
-- statement:
--   The Div Chain construction uses the l ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisibleOrdinarySelmerChainExistsIntegralRepres.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisibleOrdinarySelmerChainExistsIntegralRepres.lean#L15-L15

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_70.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisibleOrdinarySelmerChainExistsIntegralRepres
import Theorems.hex_0a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_VF_l_ne_zero
import Theorems.hex_d1.hex_d1.Thm_Formalism_L2_Th1_C_USideA_l_ne_zero
import Theorems.hex_21.hex_6b.Thm_Formalism_L2_Th1_C_USideB_l_ne_zero
import Theorems.hex_3a.hex_a5.Thm_Formalism_MainNotions_LatticeVariant_l_ne_zero
import Theorems.hex_a9.hex_d0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_ne_zero
import Theorems.hex_c8.hex_1b.Thm_GlobalTheory_BKIntegralToRational_l_ne_zero
import Theorems.hex_52.hex_33.Thm_GlobalTheory_ResSel_SmallSub_l_ne_zero
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_SelDetLength_l_ne_zero
import Theorems.hex_63.hex_1c.Thm_GlobalTheory_ToricFactor_l_ne_zero
import Theorems.hex_33.hex_12.Thm_GlobalTheory_TwistDet_l_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.DivChain
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.DivChain.l_ne_zero : ((l : ℕ) : Qbar l) ≠ 0 := by sorry
