-- Prove2me | Theorems.hex_d6.hex_a1.Thm_SquareMaximality_Dual_finPoint_finGridEquiv_symm
-- name    : SquareMaximality.Dual.finPoint_finGridEquiv_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:19.375957+00:00
-- url     : https://prove2.me/theorems/d6a15353-8928-51e8-848d-f706efdde10a
-- title:
--   Dual: fin Point fin Grid Equiv symm
-- statement:
--   The Dual construction uses the fin Point fin Grid Equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L37-L40
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L37-L40

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.finPoint_finGridEquiv_symm
    (R S : ℕ) (z : {z // z ∈ Boundary.grid R S}) :
    finPoint ((finGridEquiv R S).symm z) = z.1 := by sorry
