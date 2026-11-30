-- Prove2me | Theorems.hex_ba.hex_84.Thm_NUS_MinimalNUS_quotientCoordsQ_collision_rank
-- name    : NUS.MinimalNUS.quotientCoordsQ_collision_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:20.549818+00:00
-- url     : https://prove2.me/theorems/ba8408e6-0513-5ca8-ab0a-42e4b44241f2
-- title:
--   Minimal NUS: quotient Coords Q collision rank
-- statement:
--   The Minimal NUS construction uses the quotient Coords Q collision rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L276-L326
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L276-L326

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.MinimalNUS.quotientCoordsQ_collision_rank {p n K : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (Q : Submodule ℤ (Fin n → ℤ)) (hQ : Q ≤ S.colLat P)
    (hQr : Module.finrank ℤ Q = n - K)
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun t =>
      quotientCoordsQ b (Submodule.Quotient.mk (S.rho P t)))) = K - 1 := by sorry
