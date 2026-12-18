-- Prove2me | Theorems.hex_64.hex_fd.Thm_AdvFaultPCP_lemma_3_12
-- name    : AdvFaultPCP.lemma_3_12
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:51.848602+00:00
-- url     : https://prove2.me/theorems/64fde1b4-7e85-5649-a045-e88eaae75287
-- title:
--   Lemma 3.12: switching between tensor codes, mending fault-detecting (Item 1) and fault-tolerant with decoders (Item 2) (corrected: Enc_α = ⊗ Enc^i_α; decoders per the prose of Definition 3.2)
-- statement:
--   For $\alpha\in\{in,out\}$ and $i\in[u]$ let $C^i_\alpha$ be $[n,k_{\alpha,i},d_{\alpha,i}\ge d]_q$ codes with encoding maps $\mathrm{Enc}^i_\alpha$, $N=[n]^u$, $K_\alpha=\prod[k_{\alpha,i}]$, $C_\alpha=\bigotimes C^i_\alpha$ with $\mathrm{Enc}_\alpha=\bigotimes\mathrm{Enc}^i_\alpha$, $D_\alpha=(C_\alpha,\mathrm{Enc}_\alpha,2^N|_{\ge\lambda_\alpha})$ and $\bar{\mathcal O}(x)=(x|_{K_{in}\cap K_{out}},0^{K_{out}\setminus K_{in}})$. (1) For $\eta>1$ satisfying Lemma 2.5, $\rho=\rho(u,n,d)$ and $\lambda$'s $>0$ with $\lambda_{in}=d^u/2$, $\lambda_{run}\le\frac{d^u\rho}{32u^2n^7}$, $\lambda_{out}=\frac{8u^2n^4}{\rho}\lambda_{run}$, $\lambda_{det}=u^2n^4\lambda_{run}$, there are a circuit using $\{\mathrm{Init},\mathrm{Term},CX^*\}$, space $\le(u+1)n^u$, time $T\le16u^2n^2$, and $E_{det}\subseteq N'$, $T_{det}\subseteq[T]$ such that $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out},(2^{E_{det}}|_{\ge\lambda_{det}})^{\sqcup T_{det}})$ is a mending fault-detecting gadget for $\bar{\mathcal O}$. (2) If each $C^i_\alpha$ has a radius-$\lambda_{Dec}$ decoder ($\lambda_{Dec}\ge1$) using space $N_{Dec}$, time $T_{Dec}$ and gate set $\mathcal G_{Dec}$, then for $\lambda$'s $>0$ with $\lambda_{in}=(\lambda_{Dec}/2)^u$, $\lambda_{run}\le\frac1{n^5T_{Dec}}\big(\frac{\lambda_{Dec}^2/n}{2^{u+8}}\big)^u$, $\lambda_{out}=\big(\frac{2^{u+4}}{\lambda_{Dec}/n}\big)^unT_{Dec}\lambda_{run}$, there is a circuit using $\{\mathrm{Init},\mathrm{Term},CX^*\}\cup\mathcal G_{Dec}$, space $\le\max\{n^{u-1}|N_{Dec}|,2n^u\}$, time $T\le2u^2T_{Dec}+8un^2$ such that $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out})$ is fault-tolerant for $\bar{\mathcal O}$.
--
--   Differences from the source:
--   - correction: "Enc_α = ⊗ C^i_α" → Enc_α = ⊗ Enc^i_α; reason: typo: an encoding map is the tensor product of the encoding maps (Definition 2.3)
--   - correction: Definition 3.2: decoder = fault-tolerant gadget (R, E_run = 2^{N'}, (C, Enc, 2^{[n]}|>=lambda), (C, Enc, 2^{[n]})) → IsRadiusDecoder: E_run = (2^{N'}|>=1)^{sqcup T} (only the zero fault avoids) and output family 2^{[n]}|>=1 (exact output); reason: as printed both families contain the empty set, so no fault (not even the zero fault) is avoiding and no output is a deviation; every circuit with R(Enc x) = Enc x would be a "decoder" and the lemma would fail for a decoder that does not correct; the prose on p. 25 ("on any y within < lambda of c it outputs c; need not output anything meaningful in the presence of a fault") fixes the repair
--   - reading: rho(u,n,d) = 1/(un (n/d)^u)^eta for the absolute constant eta > 1 of Lemma 2.5 [Vid15] → binders (eta : R) (1 < eta) (TensorTestable eta), rho eta u n d; reason: Lemma 2.5 is quoted, not proved here; the statement holds for every eta > 1 for which the quoted bound holds, which contains the paper's eta
--   - encoding: u, n, d ∈ ℕ → 1 ≤ u, 1 ≤ n, 1 ≤ d; reason: ρ(u,n,d) divides by u n (n/d)^u
--   - encoding: Ō(x) = (x|_{K_in ∩ K_out}, 0^{K_out ∖ K_in}) with K_α = ∏[k_{α,i}] → κ ↦ x(κ) if every κ_i < k_{in,i}, else 0; reason: K_in ∩ K_out is the set of κ ∈ K_out with all κ_i < k_{in,i}
--   - encoding: [n, k, >= d]_q code (distance >= d) → linear code with a linear isomorphism Enc : F_q^K ~ C and DistAtLeast C d: every nonzero codeword has weight >= d; reason: same codes; the zero code is covered
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: R uses gate set G (each layer a direct product of gates of G) → UsesGateSet allows identity gates in addition to G; reason: p. 16: every dit is acted on in every timestep, idling dits by identity gates; the paper's circuits for {Init, Term, CX^*} (e.g. R_A, Definition 2.12) idle dits
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 3.12, p. 30

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 3.12 (switching between tensor codes; arXiv:2608.16860v1, pp. 30-31). For
`α ∈ {in, out}` and `i ∈ [u]` let `C^i_α` be `[n, k_{α,i}, d_{α,i} ≥ d]_q` codes with encoding maps
`Enc^i_α`, `N = [n]^u`, `K_α = ∏[k_{α,i}]`, `C_α = ⊗ C^i_α` with `Enc_α = ⊗ Enc^i_α`, and
`Ō(x) = (x|_{K_in ∩ K_out}, 0^{K_out ∖ K_in})` (Equation (15)).
1. (fault-detecting switching) For `η > 1` satisfying Lemma 2.5, `ρ = ρ(u, n, d)` and
   `λ's > 0` with `λ_in = d^u/2`, `λ_run ≤ d^u ρ/(32u²n⁷)`, `λ_out = 8u²n⁴/ρ · λ_run`,
   `λ_det = u²n⁴ λ_run`, there are a circuit using `{Init, Term, CX^*}`, space `≤ (u+1)n^u`,
   time `T ≤ 16u²n²`, and sets `E_det ⊆ N'`, `T_det ⊆ [T]`, such that
   `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out, (2^{E_det}|_{≥λ_det})^{⊔T_det})` is a mending
   fault-detecting gadget for `Ō`.
2. (fault-tolerant switching) If each `C^i_α` has a radius-`λ_Dec` decoder (`λ_Dec ≥ 1`) using
   space `N_Dec`, time `T_Dec` and gate set `G_Dec`, then for `λ's > 0` with
   `λ_in = (λ_Dec/2)^u`, `λ_run ≤ 1/(n⁵ T_Dec) · ((λ_Dec²/n)/2^{u+8})^u`,
   `λ_out = (2^{u+4}/(λ_Dec/n))^u · n T_Dec λ_run`, there is a circuit using
   `{Init, Term, CX^*} ∪ G_Dec`, space `≤ max{n^{u-1}|N_Dec|, 2n^u}` and time
   `T ≤ 2u²T_Dec + 8un²` such that `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out)` is a
   fault-tolerant gadget for `Ō`.
Here `D_α = (C_α, Enc_α, 2^N|_{≥λ_α})`. -/
theorem lemma_3_12 {F : Type} [Field F] [Fintype F] (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (kin kout : Fin u → ℕ) (Cin Cout : Fin u → Submodule F (Fin n → F))
    (Encin : ∀ i, (Fin (kin i) → F) ≃ₗ[F] Cin i) (Encout : ∀ i, (Fin (kout i) → F) ≃ₗ[F] Cout i)
    (hCin : ∀ i, DistAtLeast (Cin i) (d : ℝ)) (hCout : ∀ i, DistAtLeast (Cout i) (d : ℝ)) :
    (∀ η : ℝ, 1 < η → TensorTestable η →
      ∀ lamIn lamRun lamOut lamDet : ℝ, 0 < lamIn → 0 < lamRun → 0 < lamOut → 0 < lamDet →
      lamIn = (d : ℝ) ^ u / 2 →
      lamRun ≤ (d : ℝ) ^ u * rho η u n d / (32 * (u : ℝ) ^ 2 * (n : ℝ) ^ 7) →
      lamOut = 8 * (u : ℝ) ^ 2 * (n : ℝ) ^ 4 / rho η u n d * lamRun →
      lamDet = (u : ℝ) ^ 2 * (n : ℝ) ^ 4 * lamRun →
      ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein eout : (Fin u → Fin n) → N')
        (Edet : Finset N') (Tdet : Finset ℕ),
        UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ (u + 1) * n ^ u ∧
        R.T ≤ 16 * u ^ 2 * n ^ 2 ∧ Tdet ⊆ Finset.Icc 1 R.T ∧
        IsFDGadget R ein eout (perStep (atLeast lamRun) R.T)
          ⟨tensorEnc kin (fun _ => n) (fun i x => (Encin i x : Fin n → F)), atLeast lamIn⟩
          ⟨tensorEnc kout (fun _ => n) (fun i x => (Encout i x : Fin n → F)), atLeast lamOut⟩
          (detFamily R.T (fun t => if t ∈ Tdet then Edet else ∅) lamDet)
          {fun (x : ((i : Fin u) → Fin (kin i)) → F) (κ : (i : Fin u) → Fin (kout i)) =>
            if h : ∀ i, (κ i : ℕ) < kin i then x (fun i => ⟨κ i, h i⟩) else 0} ∧
        IsMending R ein eout (perStep (atLeast lamRun) R.T)
          ⟨tensorEnc kout (fun _ => n) (fun i x => (Encout i x : Fin n → F)), atLeast lamOut⟩
          (detFamily R.T (fun t => if t ∈ Tdet then Edet else ∅) lamDet)
          {fun (x : ((i : Fin u) → Fin (kin i)) → F) (κ : (i : Fin u) → Fin (kout i)) =>
            if h : ∀ i, (κ i : ℕ) < kin i then x (fun i => ⟨κ i, h i⟩) else 0}) ∧
    (∀ (lamDec : ℝ), 1 ≤ lamDec → ∀ (NDec : Type) [Fintype NDec] (TDec : ℕ) (GDec : Set (Gate F))
      (DecIn DecOut : Fin u → Circuit F NDec) (dinIn doutIn dinOut doutOut : Fin u → Fin n → NDec),
      (∀ i, IsRadiusDecoder (fun x => (Encin i x : Fin n → F)) lamDec (DecIn i) (dinIn i)
          (doutIn i) ∧ (DecIn i).T = TDec ∧ UsesGateSet (DecIn i) GDec) →
      (∀ i, IsRadiusDecoder (fun x => (Encout i x : Fin n → F)) lamDec (DecOut i) (dinOut i)
          (doutOut i) ∧ (DecOut i).T = TDec ∧ UsesGateSet (DecOut i) GDec) →
      ∀ lamIn lamRun lamOut : ℝ, 0 < lamIn → 0 < lamRun → 0 < lamOut →
      lamIn = (lamDec / 2) ^ u →
      lamRun ≤ 1 / ((n : ℝ) ^ 5 * TDec) * ((lamDec ^ 2 / n) / 2 ^ (u + 8)) ^ u →
      lamOut = (2 ^ (u + 4) / (lamDec / n)) ^ u * n * TDec * lamRun →
      ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein eout : (Fin u → Fin n) → N'),
        UsesGateSet R (initTermCXGates F ∪ GDec) ∧
        Fintype.card N' ≤ max (n ^ (u - 1) * Fintype.card NDec) (2 * n ^ u) ∧
        R.T ≤ 2 * u ^ 2 * TDec + 8 * u * n ^ 2 ∧
        IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
          ⟨tensorEnc kin (fun _ => n) (fun i x => (Encin i x : Fin n → F)), atLeast lamIn⟩
          ⟨tensorEnc kout (fun _ => n) (fun i x => (Encout i x : Fin n → F)), atLeast lamOut⟩
          {fun (x : ((i : Fin u) → Fin (kin i)) → F) (κ : (i : Fin u) → Fin (kout i)) =>
            if h : ∀ i, (κ i : ℕ) < kin i then x (fun i => ⟨κ i, h i⟩) else 0}) := by sorry

end AdvFaultPCP
