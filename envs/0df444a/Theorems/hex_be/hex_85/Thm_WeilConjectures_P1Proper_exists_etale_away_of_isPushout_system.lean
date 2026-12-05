-- Prove2me | Theorems.hex_be.hex_85.Thm_WeilConjectures_P1Proper_exists_etale_away_of_isPushout_system
-- name    : WeilConjectures.P1Proper.exists_etale_away_of_isPushout_system
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:49.564042+00:00
-- url     : https://prove2.me/theorems/be854d9b-c775-5f63-82a1-187affd8da67
-- title:
--   Étaleness away from an element from a compatible system of quotients
-- statement:
--   Let $B$ be noetherian, $\varphi:B\to C$ of finite type and $B\to B_n$ the base changes along surjections $R_0\to T_n$ with kernels $I_0^{n+1}$. If each $C\otimes_BB_n$ is flat and étale over $B_n$, then $C$ is étale over $B$ after inverting an element outside a given prime containing $I_0C$.
-- source:
--   Local flatness criterion (Matsumura, Commutative Ring Theory, Thm. 22.3); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits TensorProduct
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem WeilConjectures.P1Proper.exists_etale_away_of_isPushout_system {R₀ B C : CommRingCat.{u}} [IsNoetherianRing B]
    (a : R₀ ⟶ B) (φ : B ⟶ C) (hφ : φ.hom.FiniteType)
    (I₀ : Ideal R₀) (T : ℕ → CommRingCat.{u}) (t : ∀ n, R₀ ⟶ T n)
    (ht : ∀ n, Function.Surjective (t n).hom) (hker : ∀ n, RingHom.ker (t n).hom = I₀ ^ (n + 1))
    (Bn : ℕ → CommRingCat.{u}) (b : ∀ n, B ⟶ Bn n) (tb : ∀ n, T n ⟶ Bn n)
    (hB : ∀ n, IsPushout a (t n) (b n) (tb n))
    (Cn : ℕ → CommRingCat.{u}) (c : ∀ n, C ⟶ Cn n) (bc : ∀ n, Bn n ⟶ Cn n)
    (hC : ∀ n, IsPushout φ (b n) (c n) (bc n))
    (het : ∀ n, (bc n).hom.Etale)
    (q : Ideal C) [q.IsPrime] (hq : RingHom.ker (c 0).hom ≤ q) :
    ∃ s ∉ q, ((algebraMap C (Localization.Away s)).comp φ.hom).Etale := by sorry
