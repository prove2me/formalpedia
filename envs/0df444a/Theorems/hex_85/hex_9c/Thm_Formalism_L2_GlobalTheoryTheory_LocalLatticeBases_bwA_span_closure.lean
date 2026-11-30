-- Prove2me | Theorems.hex_85.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_span_closure
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_span_closure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:53:05.126328+00:00
-- url     : https://prove2.me/theorems/859c0b46-8587-4ac8-abf1-2da95f377b37
-- title:
--   Local Lattice Bases: bw A span closure
-- statement:
--   The Local Lattice Bases construction uses the bw A span closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L564-L587
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L564-L587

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_span_closure (g : Matrix (Fin r) (Fin r) K)
    (hg : g ∈ Submonoid.closure {g : Matrix (Fin r) (Fin r) K | ∃ (a b : Fin r) (c : K), c ∈ O ∧ g = 1 + Matrix.single b a c})
    (f : MvPolynomial (Fin r × Fin n) K) (hf : f ∈ bwA_span O hn ν) :
    Formalism.GradedWeylDivisibility.rowAct K g f ∈ bwA_span O hn ν := by sorry
