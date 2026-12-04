-- Prove2me | Theorems.hex_85.hex_20.Thm_Formalism_L2_KerInert_MMFour_gram_AB
-- name    : Formalism.L2.KerInert.MMFour.gram_AB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:28.257631+00:00
-- url     : https://prove2.me/theorems/85205e1d-12fc-5ca2-a174-54581139e591
-- title:
--   MMFour: gram AB
-- statement:
--   The MMFour construction uses the gram AB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L43-L59

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
variable {n n' r : ℕ} {R : Type*} [CommRing R]

theorem Formalism.L2.KerInert.MMFour.gram_AB (A : Matrix (Fin r) (Fin r) R) (g : Fin (n' * n * r) → Fin (n' * n * r) → R) (g0 : Fin r → Fin r → R)
    (hg : ∀ P x P' y, g (eIdx n' n r (P, x)) (eIdx n' n r (P', y)) = if P = P' then g0 x y else 0)
    (σ : R →+* R) (hA : ∀ a c, ∑ x, ∑ y, A a x * g0 x y * σ (A c y) = if a = c then 1 else 0) :
    ∀ i j, ∑ m, ∑ k, AB (n' := n') (n := n) A i m * g m k * σ (AB (n' := n') (n := n) A j k) =
      if i = j then 1 else 0 := by sorry
