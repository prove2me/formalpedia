-- Prove2me | Theorems.hex_5f.hex_e7.Thm_Formalism_L2_KerInert_PullbackComparison_homL_map
-- name    : Formalism.L2.KerInert.PullbackComparison.homL_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:46:53.438163+00:00
-- url     : https://prove2.me/theorems/5fe71c90-7d78-5025-a451-619a2deb9319
-- title:
--   Pullback Comparison: hom L map
-- statement:
--   The Pullback Comparison construction uses the hom L map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L495-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L495-L505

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.KerInert.PullbackComparison.homL_map {N N' : ℕ} (P : Matrix (Fin N') (Fin N') D.host.E) (Q : Matrix (Fin N) (Fin N) D.host.E)
    (L1 L2 : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L1' L2' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (h : ∀ A : Matrix (Fin N') (Fin N) D.host.E, (∀ x ∈ L1, A.mulVec x ∈ L1') → ∀ x ∈ L2, (P * A * Q).mulVec x ∈ L2') :
    ∀ B ∈ homL D L1 L1', P * B * Q ∈ homL D L2 L2' := by sorry
