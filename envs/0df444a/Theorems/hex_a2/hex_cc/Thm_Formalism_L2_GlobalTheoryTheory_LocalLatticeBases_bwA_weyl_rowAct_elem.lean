-- Prove2me | Theorems.hex_a2.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_weyl_rowAct_elem
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_weyl_rowAct_elem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:12:22.77233+00:00
-- url     : https://prove2.me/theorems/a2ccf2fb-24c5-5bbc-ba0d-05298bb7a65d
-- title:
--   Local Lattice Bases: bw A weyl row Act elem
-- statement:
--   The Local Lattice Bases construction uses the bw A weyl row Act elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L175-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L175-L182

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
variable (R : Type) [CommRing R] {r n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_weyl_rowAct_elem (hn : n ≤ r) (ν : Fin n → ℕ) (a b : Fin r) (c : R)
    (f : MvPolynomial (Fin r × Fin n) R) (hf : f ∈ Formalism.GradedWeylDivisibility.weyl R r n hn ν) :
    Formalism.GradedWeylDivisibility.rowAct R (1 + Matrix.single b a c) f ∈ Formalism.GradedWeylDivisibility.weyl R r n hn ν := by sorry
