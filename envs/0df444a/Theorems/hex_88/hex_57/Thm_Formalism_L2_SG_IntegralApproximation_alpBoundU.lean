-- Prove2me | Theorems.hex_88.hex_57.Thm_Formalism_L2_SG_IntegralApproximation_alpBoundU
-- name    : Formalism.L2.SG.IntegralApproximation.alpBoundU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:57:50.416325+00:00
-- url     : https://prove2.me/theorems/885782ec-bd02-597e-8f0c-2837a8406b7f
-- title:
--   Integral Approximation: alp Bound U
-- statement:
--   The Integral Approximation construction uses the alp Bound U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L251-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntegralApproximation.lean#L251-L310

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
open Formalism.L2.SG.DataInst Formalism.MainNotions.S.LocalSplitGroups

theorem Formalism.L2.SG.IntegralApproximation.alpBoundU (D : Formalism.BasicNotions.D7) :
    2 * D.R.rS + 2 + D.R.f + 5 ≤ D.R.k → ∀ (u u' : D.what₂.Word) (p : PlF D),
      Real.exp (-(2 * (((Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) : ℝ)) ^
          (D.R.k - 2 * D.R.rS - 2))⁻¹)) ≤ alpD u u' p ∧
        alpD u u' p ≤ Real.exp (2 * (((Nat.card (IsLocalRing.ResidueField 𝒪[(D.s.atP p).Fp]) : ℝ)) ^
          (D.R.k - 2 * D.R.rS - 2))⁻¹) := by sorry
