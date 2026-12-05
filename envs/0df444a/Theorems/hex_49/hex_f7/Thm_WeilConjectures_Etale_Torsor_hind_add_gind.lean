-- Prove2me | Theorems.hex_49.hex_f7.Thm_WeilConjectures_Etale_Torsor_hind_add_gind
-- name    : WeilConjectures.Etale.Torsor.hind_add_gind
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:35.313329+00:00
-- url     : https://prove2.me/theorems/49f7fe6f-e0b6-5f97-a65d-bf8bcfa553ac
-- title:
--   A cocycle identity for the descended algebra of a torsor cocycle
-- statement:
--   Let $R\to S$ be flat, $E$ a torsor cocycle for $S/R$ with values in a finite abelian group $\iota$ (orthogonal idempotents on $S\otimes_RS$ indexed by $\iota$ satisfying the cocycle condition), and $C$ its descended $R$-algebra. For field-valued maps $\rho_a,\rho_b:S\otimes_RC\to K$ agreeing on $C$ and $\sigma:S\otimes_RS\to K$ compatible with them, the index of $\rho_a$ plus the index of $\sigma$ equals the index of $\rho_b$ (`hind E ρa + gind E σ = hind E ρb`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Torsor
open TensorProduct
universe u v w
set_option linter.unusedSectionVars false
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
variable {R S}
variable {ι : Type*} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] (E : TorsorCocycle R S ι)
variable {K : Type*} [Field K]

theorem WeilConjectures.Etale.Torsor.hind_add_gind [Module.Flat R S] (ρa ρb : S ⊗[R] descAlg E →+* K) (σ : S ⊗[R] S →+* K)
    (hφ : ∀ c : descAlg E, ρa (1 ⊗ₜ c) = ρb (1 ⊗ₜ c))
    (hσ₁ : ∀ s : S, σ (s ⊗ₜ 1) = ρb (s ⊗ₜ 1)) (hσ₂ : ∀ s : S, σ (1 ⊗ₜ s) = ρa (s ⊗ₜ 1)) :
    hind E ρa + gind E σ = hind E ρb := by sorry
