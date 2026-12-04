-- Prove2me | Theorems.hex_4f.hex_27.Thm_Formalism_L2_SG_IntegralApproximation_v_le_iff
-- name    : Formalism.L2.SG.IntegralApproximation.v_le_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:34:10.920887+00:00
-- url     : https://prove2.me/theorems/4f279ad2-318e-5e0f-b8c0-f057dbf34863
-- title:
--   Integral Approximation: v le iff
-- statement:
--   The Integral Approximation construction uses the v le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L15-L18

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_e6.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralApproximation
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

theorem Formalism.L2.SG.IntegralApproximation.v_le_iff (L : Formalism.MainNotions.S.Loc.LocAt F E sig p) (x y : F) :
    valuation L.Fp (L.ιF x) ≤ valuation L.Fp (L.ιF y) ↔ p.valuation F x ≤ p.valuation F y := by sorry
