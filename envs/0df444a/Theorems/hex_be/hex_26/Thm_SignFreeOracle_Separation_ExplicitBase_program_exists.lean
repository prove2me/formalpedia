-- Prove2me | Theorems.hex_be.hex_26.Thm_SignFreeOracle_Separation_ExplicitBase_program_exists
-- name    : SignFreeOracle.Separation.ExplicitBase.program_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:06.672374+00:00
-- url     : https://prove2.me/theorems/be26e207-f405-42a4-bbc4-c5ee83c95f5d
-- title:
--   A stack program printing the explicit base graphs
-- statement:
--   **A stack program printing the explicit base graphs.**
--
--   There is a program $p$ of the OAI stack language, over finitely many registers, with input register $k_i$ and output register $k_o$, such that for every bit string $x$ the program started with $x$ in register $k_i$ terminates, leaving
--
--   $$
--   \mathrm{baseOutput}(|x|)\;=\;1^{N}0\,\cdot\,\big(\text{adjacency bits of }\mathrm{baseGraph}(|x|)\text{, row by row}\big),\qquad N=N(|x|)=2^{|x|^3L_0(|x|)^2},
--   $$
--
--   in register $k_o$, with all other registers empty.
--
--   The program carries out the exhaustive search of the module `SignFreeOracle_Separation_ExplicitBase`: it enumerates candidate numbers $c<2^{N^2}$, decodes each into an adjacency table, tests regularity, connectivity and girth by breadth-first search, and prints the first table that passes. No running-time bound is claimed: the explicit construction of Lemma 3.5 only requires a terminating procedure.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs, Sec. 3.2, Lemma 3.5 (explicitness of the base graphs)

import Definitions.hex_db.hex_44.Def_SignFreeOracle_Separation_ExplicitBase
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004

set_option autoImplicit false

namespace SignFreeOracle.Separation.ExplicitBase

theorem program_exists :
    ∃ (r : ℕ) (p : OAI.RationalHitting.StackLanguage.Program (Fin r)) (ki ko : Fin r),
      ∀ x : List Bool, ∃ t : ℕ,
        OAI.RationalHitting.StackLanguage.Eval p (OAI.RationalHitting.StackLanguage.single ki x)
          (OAI.RationalHitting.StackLanguage.single ko (baseOutput x.length)) t := by sorry

end SignFreeOracle.Separation.ExplicitBase
