-- Prove2me | Theorems.hex_a5.hex_d1.Thm_CityLPN_hb_complete
-- name    : CityLPN.hb_complete
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:07.964165+00:00
-- url     : https://prove2.me/theorems/a5d1b4d8-bf14-5413-a3ef-64731985709b
-- title:
--   Completeness error of the HB protocol
-- statement:
--   Setting: all arithmetic is over $\mathbb{F}_2$; a noise sampler $N$ is a finite nonempty coin set with a map to $\mathbb{F}_2$, and $\tau = \Pr[\text{bit} = 1]$ is its rate; all probabilities are uniform averages over finite coin sets. In the HB protocol the reader and the tag share a key $s \in \mathbb{F}_2^\kappa$; over rounds $r \in \rho$ the reader sends the rows of a uniform challenge matrix $C \in \mathbb{F}_2^{\rho\times\kappa}$, the tag answers $z = Cs + \nu$ with $\nu$ i.i.d. noise, and the reader accepts iff $\mathrm{wt}(z - Cs) \le t$ (Hamming weight). $\mathrm{Bin}(k,\tau)$ denotes a binomial variable, $\Pr[\mathrm{Bin}(k,\tau) > t] = \sum_{t < w \le k}\binom{k}{w}\tau^w(1-\tau)^{k-w}$. For every key $s$ and threshold $t$, an honest tag is rejected with probability exactly $$\Pr_{C,\nu}\bigl[\mathrm{wt}((Cs + \nu) - Cs) > t\bigr] = \Pr[\mathrm{Bin}(|\rho|, \tau) > t].$$
-- source:
--   N. Hopper, M. Blum, Secure human identification protocols, ASIACRYPT 2001, https://doi.org/10.1007/3-540-45682-1_4; A. Juels, S. Weis, Authenticating pervasive devices with human protocols, CRYPTO 2005, https://doi.org/10.1007/11535218_18; J. Katz, J. S. Shin, Parallel and concurrent security of the HB and HB+ protocols, EUROCRYPT 2006, https://eprint.iacr.org/2005/461 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **Completeness error of HB** (cf. Juels–Weis 2005; Katz–Shin 2006). For every key
`s`, an honest tag (responses `C s + ν` with i.i.d. noise of rate `τ`) is rejected by the
reader with threshold `t` with probability exactly `Pr[Bin(|ρ|, τ) > t]`. -/
theorem hb_complete (N : Noise) {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
    [DecidableEq κ] (s : κ → ZMod 2) (t : ℕ) :
    prob (fun w : Matrix ρ κ (ZMod 2) × (ρ → N.NC) =>
        ¬ hbVerify s t w.1 (w.1.mulVec s + N.vec w.2)) =
      binTail (Fintype.card ρ) N.rate t := by sorry

end CityLPN
