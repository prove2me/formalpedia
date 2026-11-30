-- Prove2me | Theorems.hex_a9.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_span_elem
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_span_elem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:58.654967+00:00
-- url     : https://prove2.me/theorems/a90bd970-34b9-5b31-a3f7-fdd425d896fa
-- title:
--   Local Lattice Bases: bw A span elem
-- statement:
--   The Local Lattice Bases construction uses the bw A span elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L545-L562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L545-L562

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
variable {K : Type} [Field K] (O : Subring K) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_span_elem (a b : Fin r) (c : K) (hc : c ∈ O) (f : MvPolynomial (Fin r × Fin n) K)
    (hf : f ∈ bwA_span O hn ν) : Formalism.GradedWeylDivisibility.rowAct K (1 + Matrix.single b a c) f ∈ bwA_span O hn ν := by sorry
