-- Prove2me | Theorems.hex_c9.hex_83.Thm_CityLPN_alek_ror
-- name    : CityLPN.alek_ror
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:55.330878+00:00
-- url     : https://prove2.me/theorems/c9837c22-0456-58cd-8909-a22c0ff81645
-- title:
--   Pseudorandom public keys and ciphertexts of Alekhnovich-style encryption
-- statement:
--   Setting: all arithmetic is over $\mathbb{F}_2$; a noise sampler $N$ is a finite nonempty coin set with a map to $\mathbb{F}_2$, and $\tau = \Pr[\text{bit} = 1]$ is its rate; all probabilities are uniform averages over finite coin sets. The encryption scheme has rows $I$ and columns $J$ (finite sets): the public key is $(A, b = As + e)$ with $A \in \mathbb{F}_2^{I\times J}$ uniform, the secret key is $s$, a bit $\mu$ is encrypted as $(c_1, c_2) = (r^{\mathsf T}A + e_1,\ \langle r, b\rangle + e_2 + \mu)$ and decrypted as $c_2 - \langle c_1, s\rangle$; all coordinates of $s, e, r, e_1$ and the bit $e_2$ are independent noise bits. An adversary $\mathcal{A}$ is an arbitrary function of its inputs and of a uniform coin from a finite set; it sees the public key and one ciphertext and outputs a bit. $\mathsf{advNF}_N(D) = |\Pr[D(M, Ms + e) = 1] - \Pr[D(M, u) = 1]|$ is the normal-form LPN advantage ($M$, $u$ uniform; $s$, $e$ i.i.d. noise). The reduction $\mathsf{alekRed1}(\mathcal{A},\mu)$, on a challenge $(M, y)$ with samples $I$ and secret coordinates $J$, runs $\mathcal{A}$ on the public key $(M, y)$ and an honest encryption of $\mu$ under it. The reduction $\mathsf{alekRed2}(\mathcal{A},\mu)$, on a challenge $(M, y)$ with samples $J \sqcup \{\ast\}$ and secret coordinates $I$, reads $M$ as $[A \mid b]^{\mathsf T}$ and runs $\mathcal{A}$ on the public key $(A, b)$ and the ciphertext $(y|_J,\ y_\ast + \mu)$. For every adversary $\mathcal{A}$ and bit $\mu$, $$\bigl|\Pr[\mathcal{A}(pk, \mathrm{Enc}(pk,\mu)) = 1] - \Pr[\mathcal{A}(pk^{\$}, c^{\$}) = 1]\bigr| \le \mathsf{advNF}_N(\mathsf{alekRed1}(\mathcal{A},\mu)) + \mathsf{advNF}_N(\mathsf{alekRed2}(\mathcal{A},\mu)),$$ where $pk$ is an honest public key and $(pk^{\$}, c^{\$})$ is a uniform pair of public key and ciphertext.
-- source:
--   I. Damgård, S. Park, Is public-key encryption based on LPN practical?, 2012, https://eprint.iacr.org/2012/699; N. Döttling, J. Müller-Quade, A. Nascimento, IND-CCA secure cryptography based on a variant of the LPN problem, ASIACRYPT 2012, https://doi.org/10.1007/978-3-642-34961-4_30; M. Alekhnovich, More on average case vs approximation complexity, FOCS 2003, https://doi.org/10.1109/SFCS.2003.1238204 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **Pseudorandom public keys and ciphertexts of Alekhnovich-style encryption.** For every
adversary `A` and message bit `μ`, the advantage in distinguishing an honest public key and
encryption of `μ` from a uniform pair is at most the sum of the normal-form LPN
advantages of the two fixed reductions: `alekRed1` (samples `I`, secret coordinates `J`:
the public key) and `alekRed2` (samples `Option J`, secret coordinates `I`: the ciphertext). -/
theorem alek_ror (N : Noise) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : CPAAdv I J) (μ : ZMod 2) :
    advROR N A μ ≤ advNF N (alekRed1 N A μ) + advNF N (alekRed2 A μ) := by sorry

end CityLPN
