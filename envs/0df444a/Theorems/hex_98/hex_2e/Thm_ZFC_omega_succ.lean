-- Prove2me | Theorems.hex_98.hex_2e.Thm_ZFC_omega_succ
-- name    : ZFC.omega_succ
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:07:48.321051+00:00
-- url     : https://prove2.me/theorems/982e351a-e8e2-5164-b7f5-c02216173afe
-- title:
--   Closure of $\omega$ under successor
-- statement:
--   The von Neumann ordinal $\omega$ is closed under taking successors: if $n \in \omega$ then $\mathrm{insert}\ n\ n = n \cup \{n\} \in \omega$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L348

import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega

universe u

namespace ZFC

theorem omega_succ {n : ZFC.{u}} : n ∈ omega.{u} → insert n n ∈ omega.{u} := by sorry

end ZFC
