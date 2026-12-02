-- Prove2me | Theorems.hex_d1.hex_df.Thm_SquareMaximality_Dual_card_encodedPrimalVacancies
-- name    : SquareMaximality.Dual.card_encodedPrimalVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:27.972589+00:00
-- url     : https://prove2.me/theorems/d1df4ac8-2148-5145-9af8-00056c45860a
-- title:
--   Dual: card encoded Primal Vacancies
-- statement:
--   The Dual construction uses the card encoded Primal Vacancies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L113-L116
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L113-L116

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.card_encodedPrimalVacancies (R S : ℕ) (A : Finset Point) :
    (encodedPrimalVacancies R S A).card =
      (Boundary.encodedVacancies R S A).card := by sorry
