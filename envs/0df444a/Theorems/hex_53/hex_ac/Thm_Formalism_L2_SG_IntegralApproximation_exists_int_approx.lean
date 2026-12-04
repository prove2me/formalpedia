-- Prove2me | Theorems.hex_53.hex_ac.Thm_Formalism_L2_SG_IntegralApproximation_exists_int_approx
-- name    : Formalism.L2.SG.IntegralApproximation.exists_int_approx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:59:28.422091+00:00
-- url     : https://prove2.me/theorems/53ac06bd-2a46-5214-8015-54a8ce30906d
-- title:
--   Integral Approximation: exists int approx
-- statement:
--   The Integral Approximation construction uses the exists int approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L32-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L32-L84

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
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
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IntegralApproximation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}

theorem Formalism.L2.SG.IntegralApproximation.exists_int_approx (x : F) (hx : p.valuation F x ≤ 1) :
    ∃ a : 𝓞 F, p.valuation F (x - algebraMap (𝓞 F) F a) < 1 := by sorry
