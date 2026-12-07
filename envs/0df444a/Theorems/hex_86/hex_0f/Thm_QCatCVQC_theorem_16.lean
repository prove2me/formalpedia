-- Prove2me | Theorems.hex_86.hex_0f.Thm_QCatCVQC_theorem_16
-- name    : QCatCVQC.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:47.691286+00:00
-- url     : https://prove2.me/theorems/860f2dd9-7f09-557d-a4ef-473d79fe9254
-- title:
--   Theorem 16 — Construction 5 is a PKE with everlasting search proofs of no-intrusion
-- statement:
--   Let $\mathsf{PKE}$ be a public-key encryption scheme with publicly verifiable certified deletion (Definition 18), $\mathsf{Sig}$ a post-quantum signature scheme, and suppose Construction 2 (with dual-mode family $F$, security-parameter schedule $\ell_p$ and $k$ parallel copies) is a state-preserving argument of knowledge for 3-coloring. Let $(\mathsf{red},\mathsf{wmap})$ be any Karp reduction, with polynomial-time witness map, from the certificate language
--
--   $$L=\{vk' : \exists\, cert,\ \mathsf{PKE.Ver}(vk',cert)=\mathrm{Accept}\}$$
--
--   to 3-coloring, and $b$ a polynomial bounding the length of every honest first PoNI message $(vk',\sigma)$.
--
--   Then Construction 5 — key generation $\mathsf{PKE.KeyGen}$, verification keys $(vk_p,vk_s)=(pk_{Sig},sk_{Sig})$, encryption $\mathsf{Enc}(pk,m,vk_s)=(|ct\rangle,vk',\sigma)$ with $(|ct\rangle,vk')\leftarrow\mathsf{PKE.Enc}(pk,m)$ and $\sigma\leftarrow\mathsf{Sig.Sign}(sk_{Sig},vk')$, decryption $\mathsf{PKE.Dec}$ on the $|ct\rangle$ part, and the proof of no-intrusion whose verifier checks $\mathsf{Sig.Ver}(pk_{Sig},vk',\sigma)$ and runs Construction 2's verifier on $\mathsf{red}(vk')$ — has an efficient honest PoNI prover with which it is a PKE with a public proof of no-intrusion (Definition 15) satisfying everlasting search security (Definition 16): for all QPT $\mathcal A_1,\mathcal A_P$ and every unbounded $\mathcal A_H$,
--
--   $$\Pr[1\leftarrow\mathsf{PoNI\text{-}Enc\text{-}S}(\mathcal A)]=\mathrm{negl}(\lambda).$$
--
--   This is the application of state-preserving arguments for NP: a classical party can audit that a quantum ciphertext has not been copied away, using only public verification data, without disturbing it.
--
--   **Formalization Note** Encryption and decryption are given as exact specifications of quantum algorithms (their existence as QPT circuits is part of the conclusion); the PoNI verifier's first-message length is the budget $b(\lambda)$; messages range over $\{0,1\}^\lambda$.
--
--   Differences from the source:
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: assuming the existence of PKE with publicly verifiable certified deletion and post-quantum signature schemes → for every given secure PKE P and signature scheme Sig, Construction 5 built from P and Sig; reason: Construction 5 is defined from these two components; a statement for every pair implies the existence form
--   - reading: Construction 2 is a state-preserving argument of knowledge for NP → C2StatePreservingAoK F lp k: for the dual-mode family F (two-bit inputs), security-parameter schedule lp and number of parallel copies k used by Construction 5's verifier, Construction 2's verifier with an efficient honest prover is a witness-preserving argument for 3-coloring (negligible preservation and soundness error) and an argument of knowledge; reason: 3-coloring is the NP-complete language of Construction 2
--   - reading: WPA_NP for L = {vk' : ∃ cert, PKE.Ver(vk', cert) = Accept} and the statement vk' → Construction 2 run on the 3-coloring instance red(tup[1^λ, vk']), for every Karp reduction (red, wmap) from L to 3-coloring with a polynomial-time witness map; instances of L carry 1^λ and certificates have the length of Del's output at λ; reason: Construction 2 is a protocol for 3-coloring and the prover applies the reduction coherently (p. 39); with this certificate length L is in NP, so such reductions exist (Cook–Levin) and the hypothesis is never vacuous
--   - encoding: the PoNI verifier reads (vk', σ) of any length → the first message is tup[vk', σ] within a budget b(λ) (zero-padded); longer messages are rejected; the theorem holds for every polynomial b fitting all honest (vk', σ) (C5Fits); reason: message lengths are fixed by (λ, |x|) in the protocol model of Section 3.4; for PPT/QPT components such a polynomial b always exists, so no instance is excluded
--   - encoding: if Sig.Ver rejects, immediately output reject → the remaining queries are empty and the verdict rejects; reason: the protocol model has a fixed number of rounds
--   - encoding: Enc(pk, m; vk_s) outputs (|ct⟩, vk', σ); Dec(sk, |ct'⟩) = PKE.Dec(sk, |ct⟩) → there exist QPT quantum algorithms E, D satisfying IsC5Enc (the output state is exactly Σ Pr ⊗ |tup[vk', σ]⟩⟨·| over PKE.Enc and Sig.Sign) and IsC5Dec (the output distribution is that of PKE.Dec after discarding the (vk', σ) register); reason: the formal model has no composition of quantum algorithms with classical procedures; the specifications pin the algorithms' behaviour exactly, only the circuit is left open
--   - encoding: the honest PoNI prover of Construction 5 (steps 1 and 4) → an existential efficient honest prover for the fixed verifier; reason: as for Constructions 2, 3, 4 and 6: the verifier, key generation, encryption and decryption are fixed; the theorem asserts an efficient honest prover exists
--   - reading: Definitions 15 and 18: correctness and security for every message m → messages m ∈ {0,1}^λ; reason: a quantum algorithm has a fixed classical output length per classical input, so decryption correctness for messages of every length is unsatisfiable in the model; Definition 16's game samples m ← {0,1}^λ and these are the messages Construction 5 encrypts
--   - encoding: (sk, pk) ← KeyGen, (vk_p, vk_s) ← VKGen → c5KeyGen and c5VKGen swap the components' tup[sk, pk] outputs to the tup[pk, sk] / tup[vk_p, vk_s] order of PoNIPKE; reason: tuple conventions only
--   - encoding: classical key generation algorithms → polynomial-time functions of input and coins; reason: PPT model
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 66 (PDF 69), Theorem 16

import Mathlib
import Definitions.hex_c5.hex_6b.Def_QCatCVQC_PoNI_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 16** (arXiv:2602.09282v2, p. 66, PDF 69). Construction 5 is a PKE with everlasting search
proofs of no-intrusion, assuming the existence of PKE with publicly verifiable certified deletion,
post-quantum signature schemes, and that Construction 2 is a state-preserving argument of knowledge for
NP.

Formalized for given components: a PKE with publicly verifiable certified deletion `P`
(Definition 18), a post-quantum signature scheme `Sig`, a dual-mode family `F` with parameters
`lp, k` for which Construction 2 is a state-preserving argument of knowledge for 3-coloring, every
Karp reduction `(red, wmap)` of the certificate language of step 3 to 3-coloring, and every polynomial
first-message budget `b` fitting the honest `(vk', σ)`. Then Construction 5 — key generation `c5KeyGen P`,
verification-key generation `c5VKGen Sig`, any encryption and decryption algorithms implementing the
construction's `Enc` and `Dec`, and the PoNI verifier `c5PoNIVerifier` — with some efficient honest
PoNI prover is a PKE with a public proof of no-intrusion (Definition 15) with everlasting search
security (Definition 16). -/
theorem theorem_16 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G)
    (P : PVCDPKE G) (hPKE : P.IsSecure)
    (Sig : SigScheme) (hSig : Sig.IsSecure (G := G))
    (F : DMTF G) (lp k : ℕ → ℕ → ℕ) (hC2 : C2StatePreservingAoK F lp k)
    (red : Str → Str) (wmap : Str → Str → Str) (hred : IsKarpRedThreeCol P red wmap)
    (b : ℕ → ℕ) (hb : PolyBounded b) (hfit : C5Fits P Sig b) :
    ∃ (E D : QAlg G), E.IsQPT ∧ IsC5Enc P Sig E ∧ D.IsQPT ∧ IsC5Dec P D ∧
      ∃ (Pr : (l : ℕ) → (x : Str) → Strategy G ((c5PoNIVerifier Sig F lp k red b).sh l x))
        (inLen : ℕ → Str → ℕ),
        let S : PoNIPKE G := ⟨c5KeyGen P, c5VKGen Sig, E, D,
          ⟨c5PoNIVerifier Sig F lp k red b, Pr, inLen, fun _ _ => 0⟩⟩
        S.IsPKEwithPoNI ∧ S.EverlastingSearch := by sorry

end QCatCVQC
