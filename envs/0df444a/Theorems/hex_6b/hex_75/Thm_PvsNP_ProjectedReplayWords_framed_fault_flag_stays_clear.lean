-- Prove2me | Theorems.hex_6b.hex_75.Thm_PvsNP_ProjectedReplayWords_framed_fault_flag_stays_clear
-- name    : PvsNP.ProjectedReplayWords.framed_fault_flag_stays_clear
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T11:27:30.774665+00:00
-- url     : https://prove2.me/theorems/6b75a6b5-8dab-5139-be02-4d20d6d3cb14
-- title:
--   A framed mismatch flag stays clear under projected cleanup and replay
-- statement:
--   Let signed physical primitive actions be permutations. Project physical work states to an abstract worker and map physical recipes into a group acting on that worker. Suppose projection commutes with the interpreted action on each primitive. Each block records the first projected readout, executes a cleanup, and compares the stored readout to that after a replay word. Suppose the decoded cleanup after the first word is identity, and the decoded replay and first words agree within each block. The mismatch flag begins false and each block ORs it with the comparison mismatch. Prove that the flag is false after all blocks, allowing different seeds and words.
-- source:
--   Sequential relational verification of compute-copy-uncompute and replay, with free group words for projected effects.

import Mathlib

set_option autoImplicit false

theorem PvsNP.ProjectedReplayWords.framed_fault_flag_stays_clear {Label Physical Work G : Type} [Group G]
    (physical : FreeGroup Label →* Equiv.Perm Physical)
    (decode : FreeGroup Label →* G) (action : G →* Equiv.Perm Work)
    (project : Physical → Work) (observe : Work → Bool)
    (onLabel : ∀ a x, project (physical (FreeGroup.of a) x) =
      action (decode (FreeGroup.of a)) (project x))
    (first reset replay : ℕ → FreeGroup Label) (seed : ℕ → Physical)
    (fault : ℕ → Bool) (blocks : ℕ)
    (initial : fault 0 = false)
    (update : ∀ i < blocks, fault (i+1) =
      (fault i || (observe (project (physical (first i) (seed i))) !=
        observe (project (physical (replay i) (physical (reset i) (physical (first i) (seed i))))))))
    (cleanup : ∀ i < blocks, decode (reset i * first i) = 1)
    (same : ∀ i < blocks, decode (replay i) = decode (first i)) :
    fault blocks = false := by
  sorry
