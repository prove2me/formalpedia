-- Prove2me | Theorems.hex_d8.hex_9b.Thm_CitySE_eam_not_cpa
-- name    : CitySE.eam_not_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:06:10.978423+00:00
-- url     : https://prove2.me/theorems/d89b57c8-d214-5d38-9ae7-902d464ea005
-- title:
--   Encrypt-and-MAC is not IND-CPA secure
-- statement:
--   Let $\mathrm{Sc}$ be any symmetric encryption scheme and $\mathrm{Mac}$ any deterministic MAC on its messages whose honest tags verify, with nonempty key and coin spaces. Let $m_0\ne m_1$ and $q_E\ge2$. The fixed adversary `eamAtk` queries $(m_0,m_0)$ and then $(m_0,m_1)$ and outputs $1$ iff the two tags differ. Against Encrypt-and-MAC,
--   $$\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{EaM}}(\mathrm{eamAtk})\ge 1-\mathrm{Adv}^{\mathrm{suf}}_{\mathrm{Mac}}(\mathrm{colForger}),$$
--   where `colForger` asks for the tag $t$ of $m_0$ and submits $(m_1,t)$. So for every strongly unforgeable MAC the IND-CPA advantage is close to $1$.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025 (Encrypt-and-MAC is not IND-CPA for deterministic MACs)

import Definitions.hex_dc.hex_5e.Def_CitySE

namespace CitySE

open CityEtM

/-- **Encrypt-and-MAC is not IND-CPA** (Bellare–Namprempre 2000). Let `Mac` be a MAC on the
messages of `Sc` whose honest tags verify, and let `m₀ ≠ m₁`. With two encryption queries,
the fixed attack `eamAtk` has IND-CPA advantage at least `1 - advSUF(Mac, colForger m₀ m₁)`
against `EaM Sc Mac`: for a strongly unforgeable MAC the advantage is close to `1`. -/
theorem eam_not_cpa (Sc : SE) [DecidableEq Sc.M] (Mac : MAC Sc.M) [Nonempty Sc.K] [Nonempty Sc.ρ]
    [Nonempty Mac.Kt] (hMAC : ∀ kt m, Mac.vrfy kt m (Mac.tag kt m) = true)
    (m₀ m₁ : Sc.M) (hne : m₀ ≠ m₁) (qE : ℕ) (hq : 2 ≤ qE) :
    1 - advSUF Mac (colForger Mac m₀ m₁) ≤ advCPA (EaM Sc Mac) qE (eamAtk Sc Mac m₀ m₁) := by
  sorry

end CitySE
