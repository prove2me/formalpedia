-- Prove2me | Theorems.hex_ce.hex_10.Thm_Formalism_L2_KerInert_PullbackComparison_iter_eq_taylor
-- name    : Formalism.L2.KerInert.PullbackComparison.iter_eq_taylor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:32.681778+00:00
-- url     : https://prove2.me/theorems/ce10e08b-97d2-5934-94b6-d33046450d98
-- title:
--   Pullback Comparison: iter eq taylor
-- statement:
--   The Pullback Comparison construction uses the iter eq taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L52-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L52-L77

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod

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

theorem Formalism.L2.KerInert.PullbackComparison.iter_eq_taylor (G : VC D N N' → ℂ) (hG : AnalyticOnNhd ℂ G Set.univ) {m : ℕ}
    (g : Fin m → D.what₂.Tau × Fin N' × Fin N) (α : Mono D N N')
    (h : Multiset.map g Finset.univ.val = Finsupp.toMultiset α) :
    iteratedFDeriv ℂ m G 0 (fun j => coordV D (g j)) =
      (α.prod fun _ n => (n.factorial : ℂ)) * taylor D G α := by sorry
