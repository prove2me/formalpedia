-- Prove2me | Theorems.hex_be.hex_0d.Thm_MoserTardos_tableLaw_isPMF
-- name    : MoserTardos.tableLaw_isPMF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:38:00.669046+00:00
-- url     : https://prove2.me/theorems/be0dad10-8ea2-45d4-b003-1147828452ba
-- title:
--   Moser Tardos: table Law is PMF
-- statement:
--   The Moser Tardos construction uses the table Law is PMF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L110-L112
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L110-L112

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom

theorem MoserTardos.tableLaw_isPMF {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {P : ι → α → ℝ}
    (hP : IsPMF P) (L : ℕ) : IsPMF (tableLaw P L) := by sorry
