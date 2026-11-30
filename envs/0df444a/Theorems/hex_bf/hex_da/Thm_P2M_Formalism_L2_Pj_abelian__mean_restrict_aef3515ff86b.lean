-- Prove2me | Theorems.hex_bf.hex_da.Thm_P2M_Formalism_L2_Pj_abelian__mean_restrict_aef3515ff86b
-- name    : P2M_Formalism_L2_Pj_abelian__mean_restrict_aef3515ff86b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:31:28.10122+00:00
-- url     : https://prove2.me/theorems/bfda7aa1-9105-5310-90bc-682e74843c1d
-- title:
--   P2 M Formalism L2 Pj abelian  mean restrict aef3515ff86b: P2 M Formalism L2 Pj abelian  mean restrict aef3515ff86b
-- statement:
--   The P2 M Formalism L2 Pj abelian  mean restrict aef3515ff86b construction uses the P2 M Formalism L2 Pj abelian  mean restrict aef3515ff86b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/LinkNum.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/LinkNum.lean#L12-L39

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CmNumbersLink
import Definitions.hex_2c.hex_62.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.abelian₂
open NumberField Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.L2.LamCM
variable {D : D7}

theorem P2M_Formalism_L2_Pj_abelian__mean_restrict_aef3515ff86b {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ) :
    (∑ σ : L →+* ℂ, f (σ.comp (algebraMap K L))) / (Module.finrank ℚ L : ℝ) =
      (∑ τ : K →+* ℂ, f τ) / (Module.finrank ℚ K : ℝ) := by sorry

alias «Formalism».«L2».«Pj».«abelian₂».«mean_restrict» := P2M_Formalism_L2_Pj_abelian__mean_restrict_aef3515ff86b
