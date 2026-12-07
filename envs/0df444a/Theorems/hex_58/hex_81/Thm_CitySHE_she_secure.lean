-- Prove2me | Theorems.hex_58.hex_81.Thm_CitySHE_she_secure
-- name    : CitySHE.she_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:26:05.542245+00:00
-- url     : https://prove2.me/theorems/58815de5-3f36-50c1-905e-7a66b6f0316b
-- title:
--   Semantic security of the CHKV somewhat homomorphic scheme (Theorem 3.1)
-- statement:
--   For every sampler $S$, LHE scheme $\Psi$, $m$, and adversary $A$ against the SHE semantic-security game with $m$ messages,
--   $$\mathrm{Adv}^{\mathrm{she}}_{S,\Psi}(A)\ \le\ \sum_{b\in\{0,1\}}\Bigl(\mathrm{Adv}^{\mathrm{lhe}}_{\Psi}(\mathsf{lheRed}_b)+\mathrm{Adv}^{\mathrm{kdm}}_S(\mathsf{kdmRed}_{b,\tilde t})+\mathrm{Adv}^{\mathrm{kdm}}_S(\mathsf{kdmRed}_{b,0})+\mathrm{Adv}^{\mathrm{lpn}}_S(\mathsf{lpnRed}_b)\Bigr),$$
--   where the reductions are fixed in the definition file and use $A$ as a black box. KDM security of sparse diagonal LPN (Lemma 2.4) is taken as an assumption; no circular-security assumption is used.
-- source:
--   H. Corrigan-Gibbs, A. Henzinger, Y. T. Kalai, V. Vaikuntanathan, Somewhat Homomorphic Encryption from Linear Homomorphism and Sparse LPN, EUROCRYPT 2025, https://eprint.iacr.org/2024/1760 (Construction 3.2, Theorem 3.1, Lemma 2.4, Appendix B Claims B.1-B.5)

import Definitions.hex_19.hex_27.Def_CitySHE

namespace CitySHE

/-- **Semantic security from KDM-secure sparse diagonal LPN, sparse LPN and LHE**
(Theorem 3.1, security; Lemma 2.4 is taken as the KDM assumption). For every SHE
adversary `A`, its advantage is at most the sum over sides `b` of the LHE advantage of
`lheRed`, the two KDM advantages of `kdmRed` (messages `ext t` and `0`), and the sparse-LPN
advantage of `lpnRed`. No circular-security assumption is used. -/
theorem she_secure {q n : ℕ} [NeZero q] (S : Samp q n) (Ψ : LHE q n) {m : ℕ}
    (A : SHEAdv Ψ m) :
    advSHE S Ψ A ≤
      ∑ b : Bool, (advLHE Ψ (lheRed S Ψ A b) + advKDM S (kdmRed S Ψ A b false) +
        advKDM S (kdmRed S Ψ A b true) + advLPN S (lpnRed S Ψ A b)) := by
  sorry

end CitySHE
