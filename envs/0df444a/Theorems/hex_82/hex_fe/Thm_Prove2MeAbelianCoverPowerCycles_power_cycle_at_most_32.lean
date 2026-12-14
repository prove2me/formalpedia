-- Prove2me | Theorems.hex_82.hex_fe.Thm_Prove2MeAbelianCoverPowerCycles_power_cycle_at_most_32
-- name    : Prove2MeAbelianCoverPowerCycles.power_cycle_at_most_32
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:31:52.914341+00:00
-- url     : https://prove2.me/theorems/82febcd2-9567-523d-a1b1-ee4daf73445d
-- title:
--   A short power-of-two cycle for every voltage assignment
-- statement:
--   Every abelian-group voltage assignment to the subdivided K₄ gives a cover containing a simple cycle whose length is one of 4, 8, 16 and 32. [Original source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-abelian-covers/PROOF.md) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-abelian-covers/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ErdosGyarfasUniversalMain.lean)
-- source:
--   Erdős–Gyárfás power-of-two cycle question, abelian voltage-cover theorem in the Solved Conjectures proof, https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-abelian-covers/PROOF.md

import Definitions.hex_47.hex_a0.Def_Prove2MeAbelianCoverPowerCycles

open Prove2MeAbelianCoverPowerCycles

open scoped BigOperators

theorem Prove2MeAbelianCoverPowerCycles.power_cycle_at_most_32 (A : Type*) [AddCommGroup A] (w : Fin 5 → Fin 5 → A) (hw : AntisymmetricVoltage w) :
    ∃ x : Fin 5 × A, ∃ p : (cover w hw).Walk x x,
      p.IsCycle ∧ (p.length=4 ∨ p.length=8 ∨ p.length=16 ∨ p.length=32) := by sorry
