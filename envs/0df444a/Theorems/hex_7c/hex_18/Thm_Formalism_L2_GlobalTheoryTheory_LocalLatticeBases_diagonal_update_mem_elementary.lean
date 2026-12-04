-- Prove2me | Theorems.hex_7c.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diagonal_update_mem_elementary
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diagonal_update_mem_elementary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:19:13.455242+00:00
-- url     : https://prove2.me/theorems/7c18d69e-1afb-5da1-9da7-a295357a9d3b
-- title:
--   Local Lattice Bases: diagonal update mem elementary
-- statement:
--   The Local Lattice Bases construction uses the diagonal update mem elementary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L15-L27

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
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
open Formalism.BasicNotions NumberField
variable {O : Subring ℂ} {r : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diagonal_update_mem_elementary (j : Fin r) {p : ℂ} (hp : p ∈ O) :
    Matrix.diagonal (Function.update (1 : Fin r → ℂ) j p) ∈ bwA_EO O r := by sorry
