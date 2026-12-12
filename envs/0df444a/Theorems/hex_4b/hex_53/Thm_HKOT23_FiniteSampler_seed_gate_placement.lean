-- Prove2me | Theorems.hex_4b.hex_53.Thm_HKOT23_FiniteSampler_seed_gate_placement
-- name    : HKOT23.FiniteSampler.seed_gate_placement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T18:21:44.639196+00:00
-- url     : https://prove2.me/theorems/4b533bcf-ad5b-5916-9d9f-6dad692353ec
-- title:
--   Disjoint seed, target, flag, and scratch placement
-- statement:
--   Place the equality test and controlled gate on a shared flag and otherwise disjoint wire sets.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem HKOT23.FiniteSampler.seed_gate_placement (h s q b : ℕ) (loc : Fin h ↪ Fin s) (target : Fin q ↪ Fin b) :
    let N := s+b+(h+1)
    let seedWire (i : Fin h) : Fin N := ((loc i).castAdd b).castAdd (h+1)
    let dataWire (i : Fin q) : Fin N := (Fin.natAdd s (target i)).castAdd (h+1)
    let ancWire (i : Fin h) : Fin N := Fin.natAdd (s+b) i.castSucc
    let flag : Fin N := Fin.natAdd (s+b) (Fin.last h)
    ∃ (E : Fin (h+1+h) ↪ Fin N) (f : Fin (q+1) ↪ Fin N),
      f (Fin.last q)=flag ∧ E ((Fin.last h).castAdd h)=flag ∧
      (∀ i, E (i.castSucc.castAdd h)=seedWire i) ∧
      (∀ i, E (Fin.natAdd (h+1) i)=ancWire i) ∧
      (∀ i, f i.castSucc=dataWire i) ∧
      ∀ i : Fin q, f i.castSucc ∉ Set.range E := by sorry
