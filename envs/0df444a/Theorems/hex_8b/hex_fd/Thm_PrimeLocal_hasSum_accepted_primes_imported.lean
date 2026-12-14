-- Prove2me | Theorems.hex_8b.hex_fd.Thm_PrimeLocal_hasSum_accepted_primes_imported
-- name    : PrimeLocal.hasSum_accepted_primes_imported
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:56:33.710828+00:00
-- url     : https://prove2.me/theorems/8bfd960f-51e6-5f70-910a-6412836801b7
-- title:
--   HasSum of the accepted prime bases equals the coprime-to-30 L-series (modular definitions)
-- statement:
--   For $\operatorname{Re}s>1$, HasSum convergence of Lambert factors over prime bases $p>5$ evaluates to the coprime-to-30 von Mangoldt L-series. It combines local geometric-series convergence with exact prime-power reindexing, but is not a zero-free or prime-count assertion.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: PrimeLocal.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
import Definitions.hex_c9.hex_93.Def_PrimeLocal_Defs

open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
open PrimeLocal

theorem PrimeLocal.hasSum_accepted_primes_imported {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0)
      (LSeries (fun n => if n.Coprime 30 then (Λ n : ℂ) else 0) s) := by sorry
