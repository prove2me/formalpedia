-- Prove2me | Theorems.hex_bf.hex_38.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_localization_of_mem__51f15d947f42
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_localization_of_mem__51f15d947f42
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:14:20.73834+00:00
-- url     : https://prove2.me/theorems/bf388cb1-5683-5d87-8721-1f52572374ed
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases mem localization of mem  51f15d947f42: P2 M Formalism L2 Global Theory Theory Local Lattice Bases mem localization of mem  51f15d947f42
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases mem localization of mem  51f15d947f42 construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases mem localization of mem  51f15d947f42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L105-L107

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E]
variable {E : Type} [Field E] [NumberField E]

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_localization_of_mem__51f15d947f42 (P : Ideal (𝓞 E)) [P.IsPrime] {n : ℕ} {M : Submodule (𝓞 E) (Fin n → E)} {x : Fin n → E}
    (h : x ∈ M) : x ∈ Formalism.HermitianLatticesTheory.localization₂ P M := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«mem_localization_of_mem₂» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_localization_of_mem__51f15d947f42
