-- Prove2me | Theorems.hex_75.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_normSq_lattice_function_eq
-- name    : Formalism.L2.GlobalTheoryTheory.normSq_lattice_function_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:41.257287+00:00
-- url     : https://prove2.me/theorems/75daefb6-46c1-5c37-b315-490a62c82d4e
-- title:
--   Global Theory Theory: norm Sq lattice function eq
-- statement:
--   The Global Theory Theory construction uses the norm Sq lattice function eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L32-L32

import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions NumberField

theorem Formalism.L2.GlobalTheoryTheory.normSq_lattice_function_eq (Λ : AddSubgroup ℂ) (G : ℂ → ℂ) : GL3Theta.normSq1 Λ G = normSq1 Λ G := by sorry
