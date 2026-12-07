-- Prove2me | Theorems.hex_86.hex_0f.Thm_CitySE_mte_cpa
-- name    : CitySE.mte_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:06:10.975437+00:00
-- url     : https://prove2.me/theorems/860ff148-e844-503c-b25a-cc955abb8a96
-- title:
--   MAC-then-Encrypt preserves IND-CPA
-- statement:
--   For every symmetric encryption scheme $\mathrm{Sc}$, every MAC on $X$, every encoding $e:X\times T\simeq M$, every budget $q_E$ and every IND-CPA adversary $A$ against MAC-then-Encrypt,
--   $$\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{MtE}}(A)=\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{Sc}}(\mathrm{mteCpaRed}(A)),$$
--   where the fixed reduction samples a MAC key and sends each query $(m_0,m_1)$ as $(e(m_0,\mathrm{tag}(m_0)),e(m_1,\mathrm{tag}(m_1)))$.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025 (MtE preserves IND-CPA)

import Definitions.hex_dc.hex_5e.Def_CitySE

namespace CitySE

open CityEtM

/-- **MAC-then-Encrypt preserves IND-CPA.** For every scheme `Sc`, MAC `Mac` on `X`,
encoding `e : X × T ≃ Sc.M`, budget `qE` and IND-CPA adversary `A` against MtE, the
advantage of `A` equals the IND-CPA advantage against `Sc` of `mteCpaRed A`. -/
theorem mte_cpa (Sc : SE) {X : Type} (Mac : MAC X) (e : X × Mac.T ≃ Sc.M) (qE : ℕ)
    (A : OAdv (X × X) (Option Sc.C) Bool) :
    advCPA (MtE Sc Mac e) qE A = advCPA Sc qE (mteCpaRed Sc Mac e A) := by sorry

end CitySE
