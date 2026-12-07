-- Prove2me | Theorems.hex_9d.hex_49.Thm_CityLPN_alek_cpa
-- name    : CityLPN.alek_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:53.637935+00:00
-- url     : https://prove2.me/theorems/9d494e23-febc-5208-ad15-268b80100dd9
-- title:
--   IND-CPA security of Alekhnovich-style encryption from normal-form LPN
-- statement:
--   Setting: all arithmetic is over $\mathbb{F}_2$; a noise sampler $N$ is a finite nonempty coin set with a map to $\mathbb{F}_2$, and $\tau = \Pr[\text{bit} = 1]$ is its rate; all probabilities are uniform averages over finite coin sets. The encryption scheme has rows $I$ and columns $J$ (finite sets): the public key is $(A, b = As + e)$ with $A \in \mathbb{F}_2^{I\times J}$ uniform, the secret key is $s$, a bit $\mu$ is encrypted as $(c_1, c_2) = (r^{\mathsf T}A + e_1,\ \langle r, b\rangle + e_2 + \mu)$ and decrypted as $c_2 - \langle c_1, s\rangle$; all coordinates of $s, e, r, e_1$ and the bit $e_2$ are independent noise bits. An adversary $\mathcal{A}$ is an arbitrary function of its inputs and of a uniform coin from a finite set; it sees the public key and one ciphertext and outputs a bit. $\mathsf{advNF}_N(D) = |\Pr[D(M, Ms + e) = 1] - \Pr[D(M, u) = 1]|$ is the normal-form LPN advantage ($M$, $u$ uniform; $s$, $e$ i.i.d. noise). The reduction $\mathsf{alekRed1}(\mathcal{A},\mu)$, on a challenge $(M, y)$ with samples $I$ and secret coordinates $J$, runs $\mathcal{A}$ on the public key $(M, y)$ and an honest encryption of $\mu$ under it. The reduction $\mathsf{alekRed2}(\mathcal{A},\mu)$, on a challenge $(M, y)$ with samples $J \sqcup \{\ast\}$ and secret coordinates $I$, reads $M$ as $[A \mid b]^{\mathsf T}$ and runs $\mathcal{A}$ on the public key $(A, b)$ and the ciphertext $(y|_J,\ y_\ast + \mu)$. For every adversary $\mathcal{A}$, $$\bigl|\Pr[\mathcal{A}(pk, \mathrm{Enc}(pk,0)) = 1] - \Pr[\mathcal{A}(pk, \mathrm{Enc}(pk,1)) = 1]\bigr| \le \sum_{\mu\in\{0,1\}}\Bigl(\mathsf{advNF}_N(\mathsf{alekRed1}(\mathcal{A},\mu)) + \mathsf{advNF}_N(\mathsf{alekRed2}(\mathcal{A},\mu))\Bigr).$$
-- source:
--   M. Alekhnovich, More on average case vs approximation complexity, FOCS 2003, https://doi.org/10.1109/SFCS.2003.1238204; I. Damgård, S. Park, Is public-key encryption based on LPN practical?, 2012, https://eprint.iacr.org/2012/699; N. Döttling, J. Müller-Quade, A. Nascimento, IND-CCA secure cryptography based on a variant of the LPN problem, ASIACRYPT 2012, https://doi.org/10.1007/978-3-642-34961-4_30 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **IND-CPA security of Alekhnovich-style encryption.** The left-or-right advantage of every
adversary `A` is at most the sum of four normal-form LPN advantages of fixed reductions. -/
theorem alek_cpa (N : Noise) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : CPAAdv I J) :
    advCPA N A ≤ advNF N (alekRed1 N A 0) + advNF N (alekRed2 A 0) +
      (advNF N (alekRed1 N A 1) + advNF N (alekRed2 A 1)) := by sorry

end CityLPN
