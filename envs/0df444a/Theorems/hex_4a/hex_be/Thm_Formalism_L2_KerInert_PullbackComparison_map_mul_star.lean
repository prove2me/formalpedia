-- Prove2me | Theorems.hex_4a.hex_be.Thm_Formalism_L2_KerInert_PullbackComparison_map_mul_star
-- name    : Formalism.L2.KerInert.PullbackComparison.map_mul_star
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:45:49.379289+00:00
-- url     : https://prove2.me/theorems/4abeba46-b7cd-5b17-a6ed-8810b4aa0b11
-- title:
--   Pullback Comparison: map mul star
-- statement:
--   The Pullback Comparison construction uses the map mul star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L353-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L353-L355

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.L2.KerInert.PullbackComparison.map_mul_star (φ : D.host.E →+* ℂ) {n : ℕ} (γ : Matrix (Fin n) (Fin n) D.host.E)
    (hγ : γ * star γ = 1) : γ.map φ * star (γ.map φ) = 1 := by sorry
