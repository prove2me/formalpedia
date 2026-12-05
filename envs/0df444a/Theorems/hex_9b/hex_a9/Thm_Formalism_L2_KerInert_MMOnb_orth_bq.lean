-- Prove2me | Theorems.hex_9b.hex_a9.Thm_Formalism_L2_KerInert_MMOnb_orth_bq
-- name    : Formalism.L2.KerInert.MMOnb.orth_bq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:42.333572+00:00
-- url     : https://prove2.me/theorems/9ba91dd3-45b9-5a85-98ab-471b746f49de
-- title:
--   MMOnb: orth bq
-- statement:
--   The MMOnb construction uses the orth bq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L239-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L239-L267

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}

theorem Formalism.L2.KerInert.MMOnb.orth_bq {m : ℕ} (e : Fin m → Matrix (Fin 1) (Fin 1) D.host.E) (n dn : Fin m → ℕ)
    (Q : Fin m → Matrix (Fin 4) (Fin 4) ℤ) (hn0 : ∀ i, n i ≠ 0) (hd0 : ∀ i, dn i ≠ 0)
    (hQ : ∀ i k l, ∑ j, Q i k j * Q i l j = ((n i * dn i : ℕ) : ℤ) * if k = l then 1 else 0)
    (horth : ∀ i j, i ≠ j → hYY D (e i) (e j) = 0)
    (hval : ∀ i, hYY D (e i) (e i) = (((n i : ℚ) / (dn i : ℚ) : ℚ) : D.host.K)) (ik jl : Fin m × Fin 4) :
    hYY D (bq e n Q ik) (bq e n Q jl) = if ik = jl then 1 else 0 := by sorry
