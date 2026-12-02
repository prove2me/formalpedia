-- Prove2me | Theorems.hex_52.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_substitution_rename
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:11:56.949405+00:00
-- url     : https://prove2.me/theorems/520be4f2-3745-5f23-a366-e56ed5665d37
-- title:
--   Local Lattice Bases: substitution rename
-- statement:
--   The Local Lattice Bases construction uses the substitution rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L636-L644
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L636-L644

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_rename (o : ι → Matrix (Fin N) (Fin N) ℂ) (τ : ι) (q : MvPolynomial (Fin N × Fin N) ℂ) :
    subP o (MvPolynomial.rename (Prod.mk τ) q) = MvPolynomial.rename (Prod.mk τ) (Formalism.GradedWeylDivisibility.rowAct ℂ (o τ) q) := by sorry
