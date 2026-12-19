-- Prove2me | Theorems.hex_a5.hex_72.Thm_UpperTheory_V_Cu_RankFourResidualFlag_chi_mul
-- name    : UpperTheory.V.Cu.RankFourResidualFlag.chi_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T03:44:00.645483+00:00
-- url     : https://prove2.me/theorems/a572d2e4-c8f6-5316-a8ec-af03f0efcb69
-- title:
--   Rank Four Residual Flag: chi mul
-- statement:
--   The Rank Four Residual Flag construction uses the chi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/ConjDiag.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/ConjDiag.lean#L56-L58

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_69.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_ConjDiag
import Theorems.hex_59.hex_f4.Thm_Formalism_CyclotomicNorms_CycleChains_chi_mul
import Theorems.hex_ef.hex_12.Thm_Formalism_L2_NCov_chi_mul
import Theorems.hex_5d.hex_b9.Thm_Formalism_L2_SG_Pf_BunA_chi_mul
import Theorems.hex_c2.hex_21.Thm_GlobalTheory_RootEx_Model_chi_mul
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_2f.hex_9e.Thm_PI_IsoDetW_Loc_chi_mul
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourResidualFlag
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem UpperTheory.V.Cu.RankFourResidualFlag.chi_mul {c : Coef l} (D : Raw Ω c) (pr : Bool) (g : G ℚ Ω) :
    chi D pr 0 g * chi D pr 3 g = chi D pr 1 g * chi D pr 2 g := by sorry
