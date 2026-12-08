-- Prove2me | Theorems.hex_64.hex_19.Thm_PDPCPolar_theorem_2
-- name    : PDPCPolar.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:06.497081+00:00
-- url     : https://prove2.me/theorems/64196d42-50a5-529d-90e5-85d7574a30a1
-- title:
--   Theorem 2: the $d$-ary polar EACSS scheme on a PDPC channel: resources, fidelity $\ge1-(\sqrt{\bar P_{e,X}}+\sqrt{\bar P_{e,Z}})^2$, SC error bounds, net rate $\to-H(A|B)_\sigma$
-- statement:
--   Let $d$ be prime, $N$ a PDPC channel (7), $p$ a probability vector, $\sigma_{AB}=N_B[\chi_{AB}]$ with $|\chi\rangle=\sum_k\sqrt{p_k}|k\rangle|k\rangle$, and $0<\beta<\frac12$. For $m=2^n$ let $H=K_m^T$ and let the registers be given by (47) (good sets (44) at threshold $2^{-m^\beta}$). Then for every $n$:
--   1. $H=K_m^T$ is invertible;
--   2. for all decoders $\{\Lambda^{(y)}_w\}$, $\{\Gamma^{(y)}_w\}$ (families of POVMs) for the transformed amplitude and phase information, with average error probabilities $\bar P_{e,Z}$ (49) and $\bar P_{e,X}$ (54), the scheme of Theorem 1 with $H=K_m^T$ and the POVMs (50) and $\Gamma'(-x;-y)$ from (55) is implemented by the one-way LOCC protocol of Lemma 4 (same output on $\bar A\bar R$), and the fidelity of its output on $\bar A\bar R$ ($|\bar A|$ qudit pairs of local dimension $d$) with the maximally entangled state is at least $1-(\sqrt{\bar P_{e,X}}+\sqrt{\bar P_{e,Z}})^2$;
--   3. the protocol consumes $|\underline A|$ maximally entangled pairs and its message has $|\check A|+|\hat A|+2|\underline A|$ dits;
--   4. successive-cancellation amplitude decoders exist; each is a POVM family and has $\bar P_{e,Z}\le(d-1)m2^{-m^\beta}$;
--   5. projective measurements $\Pi^{(i)}_{v|v^m_{i+1}}$ attaining $P_{\rm err}(W^{(i)}_{P,m})$ for every $i\in G_P$ exist; for every such family the SC phase decoder (58) is a POVM family and has $\bar P_{e,X}\le4(d-1)m2^{-m^\beta}$.
--
--   Moreover the net rate $(|\bar A|-|\underline A|)\log_2d/m$ converges to $-H(A|B)_\sigma$ as $m=2^n\to\infty$.
--
--   Differences from the source:
--   - reading: Theorem 2 does not restate its setting → σ_AB = N_B[χ_AB] with N a PDPC channel (IsPDPC α) and χ = Σ_k √p_k |k⟩|k⟩, p a probability vector; reason: the standing setting of Section 4 (pp. 9-14), used by the proof and the SC bounds (the SC amplitude decoder measures B in the standard basis, lossless only for commuting outputs)
--   - reading: "generates |Ā| maximally entangled pairs of local dimension d" → the output on Ā R̄ has |Ā| qudits per side and its fidelity with Φ satisfies the bound of clause 2; reason: the next sentence of the theorem bounds the fidelity of this output; the generation is not exact
--   - reading: "the scheme of Theorem 1" with the decoders → the POVMs (50) and the negated phase POVMs Γ′(−x; −y) of (55); reason: p. 13: Theorem 1 needs the success probability on W_P^{⊗m}(−x), so the scheme uses Γ′(−x; −y)
--   - reading: "it consumes |A̲| such pairs and transmits |Ǎ|+|Â|+2|A̲| dits" → the Lemma 4 protocol for this code reproduces Ψ_{ĀR̄}; its message type has d^{|Ǎ|+|Â|+2|A̲|} elements and its resource is one pair per qudit of A̲; reason: the proof: "The resources follow from Lemma 4"
--   - reading: "for the successive-cancellation decoders" → existence of SC amplitude decoders and of optimal projective families is a conclusion; the bounds hold for every SC amplitude decoder (any MAP tie-breaking) and every optimal projective family; both are POVM families; reason: the paper obtains the optimal projectors from (38) and [40, Thm 19]; putting existence in the conclusion keeps the bound non-vacuous
--   - reading: "log d" and "converges" → log₂ d; Tendsto over n with m = 2^n; reason: p. 4: logarithms base 2; m is a power of 2 (Sec. 4.1)
--   - encoding: Z(W^{(i)}_{A,m}) of the CQ channel (40) → the Bhattacharyya parameter of the joint distribution of (U_i, U^{i−1}, B^m) after measuring B^m in the standard basis (52); reason: p. 10: for PDPC channels this measurement loses no information and F(W^{(i)}_{A,m}) = Z(W^{(i)}_{A,m})
--   - encoding: indices [m] = {1, …, m} → Fin (2^n) = {0, …, m−1}; reason: Lean convention; i ↔ i + 1
--   - encoding: registers (47) as interleaved subsets permuted into code order → the register labelling EACSSCode.reg = (47); reason: p. 12: the permutation does not change the code
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Theorem 2, p. 14

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_dc.hex_19.Def_PDPCPolar_CQ
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS
import Definitions.hex_97.hex_c2.Def_PDPCPolar_LOCC
import Definitions.hex_70.hex_76.Def_PDPCPolar_Polar

open Matrix Filter Topology
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Theorem 2, p. 14 (setting of Sec. 4: `σ_AB = N_B[χ_AB]`, `N` a PDPC
channel, `|χ⟩ = ∑_k √p_k |k⟩|k⟩`, `m = 2^n`).
Let `0 < β < 1/2` and let the registers be given by (47). For every `n`: `H = K_m^T` is invertible;
for all decoders `{Λ^{(y)}_w}`, `{Γ^{(y)}_w}` (POVM families) for the transformed amplitude and phase
information with average error probabilities `P̄_{e,Z}`, `P̄_{e,X}`, the scheme of Theorem 1 with
`H = K_m^T` (POVMs (50) and the negated (55)) is implemented by the one-way LOCC protocol of
Lemma 4, which consumes `|A̲|` maximally entangled pairs and transmits `|Ǎ| + |Â| + 2|A̲|` dits, and
its output on `Ā R̄` (`|Ā|` qudit pairs of local dimension `d`) has fidelity with the maximally
entangled state at least `1 − (√P̄_{e,X} + √P̄_{e,Z})²`. For the successive-cancellation decoders
(which exist and are POVM families), `P̄_{e,Z} ≤ (d − 1) m 2^{−m^β}` and `P̄_{e,X} ≤ 4(d − 1) m 2^{−m^β}`.
The net rate `(|Ā| − |A̲|) log₂ d / m` converges to `−H(A|B)_σ` as `m = 2^n → ∞`. -/
theorem theorem_2 (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α)
    (p : ZMod d → ℝ) (hp : IsProbVec p) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    (∀ n : ℕ,
      IsUnit (polarCode n α p β).H.det ∧
      (∀ (Λdec : ((polarCode n α p β).ZIdx → ZMod d) → ((polarCode n α p β).GAIdx → ZMod d) →
          Matrix (Fin (2 ^ n) → ZMod d) (Fin (2 ^ n) → ZMod d) ℂ)
        (Γdec : ((polarCode n α p β).XIdx → ZMod d) → ((polarCode n α p β).GPIdx → ZMod d) →
          Matrix ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d))
            ((Fin (2 ^ n) → ZMod d) × (Fin (2 ^ n) → ZMod d)) ℂ),
        (∀ y, IsPOVM (Λdec y)) → (∀ y, IsPOVM (Γdec y)) →
        loccBarR (polarCode n α p β) (sigmaVec α p) (lamOfDec (polarCode n α p β) Λdec)
            (gamOfDecNeg (polarCode n α p β) Γdec) =
          margBarR (polarCode n α p β) (Psi (polarCode n α p β) (sigmaVec α p)
            (lamOfDec (polarCode n α p β) Λdec) (gamOfDecNeg (polarCode n α p β) Γdec)) ∧
        1 - (Real.sqrt (PeX (polarCode n α p β) (sigmaVec α p) Γdec) +
            Real.sqrt (PeZ (polarCode n α p β) (sigmaVec α p) Λdec)) ^ 2 ≤
          schemeFid n α p β Λdec Γdec) ∧
      Fintype.card (polarCode n α p β).Msg =
        d ^ ((polarCode n α p β).sz + (polarCode n α p β).sx + 2 * (polarCode n α p β).ell) ∧
      (∃ dec : AmpDecRule n α p β, IsSCAmp n α p β dec) ∧
      (∀ dec : AmpDecRule n α p β, IsSCAmp n α p β dec →
        (∀ y, IsPOVM (scAmpPOVM n α p β dec y)) ∧
        PeZ (polarCode n α p β) (sigmaVec α p) (scAmpPOVM n α p β dec) ≤
          ((d : ℝ) - 1) * (2 : ℝ) ^ n * thr n β) ∧
      (∃ Pm : PhaseMeasFamily d n, IsOptPhaseProj n α p β Pm) ∧
      (∀ Pm : PhaseMeasFamily d n, IsOptPhaseProj n α p β Pm →
        (∀ y, IsPOVM (scPhasePOVM n α p β Pm y)) ∧
        PeX (polarCode n α p β) (sigmaVec α p) (scPhasePOVM n α p β Pm) ≤
          4 * ((d : ℝ) - 1) * (2 : ℝ) ^ n * thr n β)) ∧
    Tendsto (fun n : ℕ => polarRate n α p β) atTop (𝓝 (negCondEnt (sigmaAB α p))) := by sorry

end PDPCPolar
