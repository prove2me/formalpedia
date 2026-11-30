-- Prove2me | Theorems.hex_8a.hex_86.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_weight_cast
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_weight_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:58:50.069911+00:00
-- url     : https://prove2.me/theorems/8a865ba9-8ac1-4af9-a464-8b302d06b9cf
-- title:
--   Local Lattice Bases: bw A weight cast
-- statement:
--   The Local Lattice Bases construction uses the bw A weight cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L384-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L384-L393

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_weight_cast (m : Fin r × Fin n →₀ ℕ) :
    Finsupp.weight (bwA_wZ r n) m = fun i => ((Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) m i : ℕ) : ℤ) := by sorry
