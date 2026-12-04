-- Prove2me | Theorems.hex_b8.hex_2d.Thm_Formalism_L2_KerInert_PullbackComparison_prod_X_eq
-- name    : Formalism.L2.KerInert.PullbackComparison.prod_X_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:47:42.385422+00:00
-- url     : https://prove2.me/theorems/b82da9d5-160e-5464-8691-9f1a5fafc64e
-- title:
--   Pullback Comparison: prod X eq
-- statement:
--   The Pullback Comparison construction uses the prod X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L90-L94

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.prod_X_eq {m : ℕ} (κ : Fin m → D.what₂.Tau × Fin N' × Fin N) :
    (∏ j, X (κ j) : MvPolynomial (D.what₂.Tau × Fin N' × Fin N) ℂ) = monomial (ak D κ) 1 := by sorry
