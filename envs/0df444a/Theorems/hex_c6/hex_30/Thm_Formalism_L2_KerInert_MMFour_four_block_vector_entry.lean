-- Prove2me | Theorems.hex_c6.hex_30.Thm_Formalism_L2_KerInert_MMFour_four_block_vector_entry
-- name    : Formalism.L2.KerInert.MMFour.four_block_vector_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:18:53.484498+00:00
-- url     : https://prove2.me/theorems/c6303d04-93eb-5e39-a66a-02ae9670a638
-- title:
--   MMFour: four block vector entry
-- statement:
--   The MMFour construction uses the four block vector entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L130-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L130-L149

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4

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
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])

theorem Formalism.L2.KerInert.MMFour.four_block_vector_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ_[p]) (b : Fin r → Matrix (Fin m') (Fin m) D.host.E)
    (v : Fin r → (D.what₂.Tau × Fin m' × Fin m → ℂ_[p]))
    (hv : ∀ i k, v i k = ∑ j, A i j * lamC lam (embT D k.1 (b j k.2.1 k.2.2)))
    (P : Fin n' × Fin n) (i : Fin r) (I : Fin n') (J : Fin n) (k : D.what₂.Tau × Fin m' × Fin m) :
    v4 eR eC lam A b (eIdx n' n r (P, i)) (blkIdx D eR eC I J k) = if P = (I, J) then v i k else 0 := by sorry
