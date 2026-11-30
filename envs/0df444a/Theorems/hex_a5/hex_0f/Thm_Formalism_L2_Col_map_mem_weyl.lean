-- Prove2me | Theorems.hex_a5.hex_0f.Thm_Formalism_L2_Col_map_mem_weyl
-- name    : Formalism.L2.Col.map_mem_weyl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:57:22.949592+00:00
-- url     : https://prove2.me/theorems/a50f0f53-020d-4859-86f8-96a9ffbb8068
-- title:
--   Col: map mem weyl
-- statement:
--   The Col construction uses the map mem weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L400-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L400-L414

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.map_mem_weyl {S : Type} [CommRing S] {r m : ℕ} (hm : m ≤ r) (ν : Fin m → ℕ)
    (f : MvPolynomial (Fin r × Fin m) ℤ) (hf : f ∈ Formalism.GradedWeylDivisibility.weyl ℤ r m hm ν) :
    MvPolynomial.map (Int.castRingHom S) f ∈ Formalism.GradedWeylDivisibility.weyl S r m hm ν := by sorry
