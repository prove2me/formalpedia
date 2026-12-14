-- Prove2me | Theorems.hex_97.hex_27.Thm_NoLowDegTest_fact_3_20
-- name    : NoLowDegTest.fact_3_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:53.574602+00:00
-- url     : https://prove2.me/theorems/972769e4-7670-5b32-9bee-56f0919f62fd
-- title:
--   Fact 3.20 — $\rho_1=q^t\,\mathbb E_{v\ne0}[P_v^{\otimes t}\rho_0P_v^{\otimes t}]$ and its matrix entries
-- statement:
--   Let $q$ be prime, $m\ge1$ and $t\in\mathbb N$. Then $\rho_1=q^t\,\mathbb E_{v\ne0^m}[P_v^{\otimes t}\rho_0P_v^{\otimes t}]$ and
--   $$\langle X|\rho_1|Y\rangle=q^t\,\mathbb E_{v\ne0^m}\big[\mathbf 1\{X\subseteq H_v\}\mathbf 1\{Y\subseteq H_v\}\big]\langle X|\rho_0|Y\rangle,$$
--   where $X\subseteq H_v$ means that every column of $X$ lies in $H_v$.
--
--   Differences from the source:
--   - encoding: m unrestricted (v ≠ 0^m is sampled) → m ≥ 1; reason: a nonzero v exists only for m ≥ 1
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Fact 3.20, p. 19

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

open Classical in
/-- Fact 3.20, arXiv:2608.00265v1, p. 19: `ρ1 = q^t E_{v≠0^m}[P_v^{⊗t} ρ0 P_v^{⊗t}]` and
`⟨X|ρ1|Y⟩ = q^t E_{v≠0^m}[1{X ⊆ H_v} 1{Y ⊆ H_v}] ⟨X|ρ0|Y⟩`, where `X ⊆ H_v` means every column of `X`
lies in `H_v`. -/
theorem fact_3_20 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    rho1 m q t =
        ((q : ℂ) ^ t * ((q : ℂ) ^ m - 1)⁻¹) •
          ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
            Pvt v t * rho0 m q t * Pvt v t ∧
      ∀ X Y : Fin t → (Fin m → ZMod q),
        rho1 m q t X Y =
          (q : ℂ) ^ t *
            (((q : ℂ) ^ m - 1)⁻¹ *
              ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
                (if ∀ j, X j ∈ hyperplane v then (1 : ℂ) else 0) *
                  (if ∀ j, Y j ∈ hyperplane v then (1 : ℂ) else 0)) *
            rho0 m q t X Y := by sorry

end NoLowDegTest
