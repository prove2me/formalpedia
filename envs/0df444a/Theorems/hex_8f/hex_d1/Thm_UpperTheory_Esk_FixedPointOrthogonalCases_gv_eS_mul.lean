-- Prove2me | Theorems.hex_8f.hex_d1.Thm_UpperTheory_Esk_FixedPointOrthogonalCases_gv_eS_mul
-- name    : UpperTheory.Esk.FixedPointOrthogonalCases.gv_eS_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:34:22.267488+00:00
-- url     : https://prove2.me/theorems/8fd1b686-88cb-582f-a6e5-9ec1f06142ff
-- title:
--   Fixed Point Orthogonal Cases: gv e S mul
-- statement:
--   The Fixed Point Orthogonal Cases construction uses the gv e S mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTailEstimateProof.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTailEstimateProof.lean#L171-L174

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_f4.hex_44.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Qminor
import Definitions.hex_aa.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicTailEstimateProof
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FixedPointOrthogonalCases
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.FixedPointOrthogonalCases.gv_eS_mul (S : Set (InfinitePlace F)) (x : GL (Fin 2) (TR.Rinf F)) (v : InfinitePlace F) :
    (gv v (eS S * x)).val 0 0 = sg S v * (gv v x).val 0 0 ∧ (gv v (eS S * x)).val 0 1 = sg S v * (gv v x).val 0 1 ∧
    (gv v (eS S * x)).val 1 0 = (gv v x).val 1 0 ∧ (gv v (eS S * x)).val 1 1 = (gv v x).val 1 1 := by sorry
