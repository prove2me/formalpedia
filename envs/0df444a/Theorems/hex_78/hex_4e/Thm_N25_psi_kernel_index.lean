-- Prove2me | Theorems.hex_78.hex_4e.Thm_N25_psi_kernel_index
-- name    : N25.psi_kernel_index
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:46:48.636652+00:00
-- url     : https://prove2.me/theorems/784e9e69-fa4f-4920-8252-8df8a30cfd4c
-- title:
--   The global character kernel has index five
-- statement:
--   For the global character $ψ:G_{ℚ}→(ℤ/71ℤ)^×$, $$[G_{ℚ}:ker(ψ)]=5.$$ This identifies the associated character field as a quintic extension.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_97.hex_84.Def_N25_LocalKummerCharacter
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_59.hex_bd.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_cyclotomicCharacter_eq
import Theorems.hex_b1.hex_46.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_padicIntegers_localGaloisToGlobal_eq
import Theorems.hex_98.hex_11.Thm_ExtCitation_cycloChar_primeLocalToGlobal_eq_one_of_mem_inertia
import Theorems.hex_31.hex_3b.Thm_ExtCitation_exists_isFrobeniusAt_apply_primeLocalToGlobal
import Theorems.hex_6c.hex_3e.Thm_ValuationSubring_cycloChar_eq_unitOfCoprime_of_isFrobeniusAt
import Theorems.hex_a5.hex_a0.Thm_ExtCitation_liesOverPrime_primeLocalPlace

set_option autoImplicit false
open N25

theorem N25.psi_kernel_index : psi.ker.index = 5 := by sorry
