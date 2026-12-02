-- Prove2me | Theorems.hex_62.hex_97.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_sum_units_gauss_coeff
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sum_units_gauss_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:16:14.923392+00:00
-- url     : https://prove2.me/theorems/629795e7-3875-5c63-ae43-59d56ad005a3
-- title:
--   Local Lattice Bases: sum units gauss coeff
-- statement:
--   The Local Lattice Bases construction uses the sum units gauss coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusIdentitiesNoKernelOfClauses.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusIdentitiesNoKernelOfClauses.lean#L27-L42

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sum_units_gauss_coeff {k : Type} [Field k] [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (c : kˣ) : ∑ b : kˣ, ψ ((c : k) * (b : k)) * ψ (-(b : k)) =
      (Fintype.card k : ℂ) * (if c = 1 then 1 else 0) - 1 := by sorry
