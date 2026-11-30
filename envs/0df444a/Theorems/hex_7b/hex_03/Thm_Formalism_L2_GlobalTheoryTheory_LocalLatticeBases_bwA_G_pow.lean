-- Prove2me | Theorems.hex_7b.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_G_pow
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_G_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:54.29424+00:00
-- url     : https://prove2.me/theorems/7b03b679-3714-5236-8f02-ed4f2e3e05d2
-- title:
--   Local Lattice Bases: bw A G pow
-- statement:
--   The Local Lattice Bases construction uses the bw A G pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L344-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L344-L350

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
variable {R : Type} [CommRing R] {r n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_G_pow (a b : Fin r) {p : MvPolynomial (Fin r × Fin n) R} {μ : Fin r → ℤ} (hp : bwA_G a b p μ) (j : ℕ) :
    bwA_G a b (p ^ j) (j • μ) := by sorry
