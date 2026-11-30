-- Prove2me | Theorems.hex_7b.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_smul
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:13.068393+00:00
-- url     : https://prove2.me/theorems/7b10e088-5f4e-4794-9174-28ca40428c3e
-- title:
--   IL: cr D smul
-- statement:
--   The IL construction uses the cr D smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L194-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PIopNorm.lean#L194-L196

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD_smul (T : Tor D) (c c' : ℂ) (A B : VC D N N' → ℂ) (z : VC D N N') :
    crD T (fun w => c * A w) (fun w => c' * B w) z = c * starRingEnd ℂ c' * crD T A B z := by sorry
