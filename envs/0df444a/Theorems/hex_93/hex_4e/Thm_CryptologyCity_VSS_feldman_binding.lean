-- Prove2me | Theorems.hex_93.hex_4e.Thm_CryptologyCity_VSS_feldman_binding
-- name    : CryptologyCity.VSS.feldman_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:18:56.4151+00:00
-- url     : https://prove2.me/theorems/934ebd45-4497-5cd4-85a9-85351d243c90
-- title:
--   Feldman commitments determine a unique polynomial
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$. For every vector $C\in G^{t+1}$ there are $s\in\mathbb Z_p$ and $c\in\mathbb Z_p^t$ such that $C$ is the Feldman commitment $(g^s,g^{c_0},\dots,g^{c_{t-1}})$ and, for all $x,\sigma\in\mathbb Z_p$,
--   $$g^\sigma=\prod_{j=0}^tC_j^{x^j}\iff\sigma=s+\sum_{j<t}c_jx^{j+1}.$$

import Definitions.hex_e5.hex_71.Def_CityVSS

open scoped ENNReal

namespace CryptologyCity.VSS

theorem feldman_binding {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g : G)
    (hg : IsCyclicGroupOfOrder g p) {t : ℕ} (C : Fin (t + 1) → G) :
    ∃ (s : ZMod p) (c : Fin t → ZMod p), C = feldmanCommit g s c ∧
      ∀ x σ : ZMod p, feldmanCheck g C x σ ↔ σ = poly s c x := by sorry

end CryptologyCity.VSS
