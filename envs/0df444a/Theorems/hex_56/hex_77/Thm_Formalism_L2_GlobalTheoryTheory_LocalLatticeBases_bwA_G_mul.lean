-- Prove2me | Theorems.hex_56.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_G_mul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_G_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:49:07.285429+00:00
-- url     : https://prove2.me/theorems/5677e3d4-80ef-52ad-9f3d-ba88eb7a3eff
-- title:
--   Local Lattice Bases: bw A G mul
-- statement:
--   The Local Lattice Bases construction uses the bw A G mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L321-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L321-L339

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_G_mul (a b : Fin r) {p q : MvPolynomial (Fin r × Fin n) R} {μ ν : Fin r → ℤ} (hp : bwA_G a b p μ)
    (hq : bwA_G a b q ν) : bwA_G a b (p * q) (μ + ν) := by sorry
