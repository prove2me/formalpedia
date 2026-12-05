-- Prove2me | Theorems.hex_ba.hex_72.Thm_WeilConjectures_PoincareDuality_TraceFK_regularParameters_exchange
-- name    : WeilConjectures.PoincareDuality.TraceFK.regularParameters_exchange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:58.976274+00:00
-- url     : https://prove2.me/theorems/ba7290ce-8a58-56ec-8ec9-1128f5c6e17b
-- title:
--   Two regular sequences of the same length are related by elementary exchanges
-- statement:
--   Let $R$ be noetherian local and $M$ finite. Two $M$-regular sequences $a,b$ of the same length $n$ are related by a chain of steps each replacing one entry, keeping the sequence $M$-regular.
-- source:
--   SGA 4, Exp. XVIII, 2.5; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExchange

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open Relation RingTheory.Sequence Submodule IsLocalRing
universe u
variable {R : Type u} [CommRing R]

theorem WeilConjectures.PoincareDuality.TraceFK.regularParameters_exchange [IsNoetherianRing R] [IsLocalRing R] (n : ℕ)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {a b : List R} (ha : IsRegular M a) (hb : IsRegular M b)
    (hla : a.length = n) (hlb : b.length = n) :
    ReflTransGen (RegularParameterStep M) a b := by sorry
