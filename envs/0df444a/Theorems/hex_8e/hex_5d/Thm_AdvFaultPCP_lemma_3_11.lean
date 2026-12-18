-- Prove2me | Theorems.hex_8e.hex_5d.Thm_AdvFaultPCP_lemma_3_11
-- name    : AdvFaultPCP.lemma_3_11
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:51.937699+00:00
-- url     : https://prove2.me/theorems/8e5d3959-b928-50ae-b2e3-27be0142bc69
-- title:
--   Lemma 3.11: fault-tolerant code switching in one direction (downwards and upwards)
-- statement:
--   For $[n_i,k_i]_q$ codes $C^i$ with encoding maps $\mathrm{Enc}^i$ ($i\in[u]$), $N^I=\prod_{i\in I}[n_i]$, $K^I=\prod_{i\in I}[k_i]$, $C^I=\bigotimes_{i\in I}C^i$ with $\mathrm{Enc}^I=\bigotimes_{i\in I}\mathrm{Enc}^i$, and $\bar i\in[u]$, $\lambda_{in},\lambda_{run}\ge0$: (1) (downwards) with $\lambda_{out}=n_{\bar i}\lambda_{in}+3n_{\bar i}^3\lambda_{run}$, $D_{in}=(C^{[u]},\mathrm{Enc}^{[u]},2^{N^{[u]}}|_{\ge\lambda_{in}})$, $D_{out}=(C^{[u]\setminus\{\bar i\}},\mathrm{Enc}^{[u]\setminus\{\bar i\}},2^{N^{[u]\setminus\{\bar i\}}}|_{\ge\lambda_{out}})$, there is a circuit using $\{\mathrm{Init},\mathrm{Term},CX^*\}$, space $|N'|\le2|N^{[u]}|$ and time $T\le n_{\bar i}^2+2$ such that $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out}^{\sqcup k_{\bar i}})$ is fault-tolerant for the identity on $\mathbb F_q^{K^{[u]}}$; (2) (upwards) with $\lambda_{out}=n_{\bar i}^2\lambda_{in}+3n_{\bar i}^3\lambda_{run}$, $D_{in}$ on $C^{[u]\setminus\{\bar i\}}$ and $D_{out}$ on $C^{[u]}$, the same holds for $(\mathcal R,(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T},D_{in}^{\sqcup k_{\bar i}},D_{out})$.
--
--   Differences from the source:
--   - encoding: the identity K^{[u]} ≅ (K^{[u]∖{ī}})^{⊔k_ī}, with [k_ī] pushed to position ī → Equiv.piSplitAt ī, messages of D^{⊔k_ī} as functions Fin k_ī → (K^{[u]∖{ī}} → F_q); reason: the paper's identification; no instance changes
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: R uses gate set G (each layer a direct product of gates of G) → UsesGateSet allows identity gates in addition to G; reason: p. 16: every dit is acted on in every timestep, idling dits by identity gates; the paper's circuits for {Init, Term, CX^*} (e.g. R_A, Definition 2.12) idle dits
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 3.11, p. 29

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 3.11 (code switching in one direction; arXiv:2608.16860v1, p. 29). For `[n_i, k_i]_q`
codes `C^i` with encoding maps `Enc^i` (`i ∈ [u]`), `N^I = ∏_{i∈I} [n_i]`, `K^I = ∏_{i∈I} [k_i]`,
`C^I = ⊗_{i∈I} C^i` with `Enc^I = ⊗_{i∈I} Enc^i`, and a fixed `ī ∈ [u]`:
1. (downwards) for `λ_in, λ_run ≥ 0` and `λ_out = n_ī λ_in + 3 n_ī³ λ_run`, there is a circuit
   using `{Init, Term, CX^*}`, space `|N'| ≤ 2|N^{[u]}|` and time `T ≤ n_ī² + 2` such that
   `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out^{⊔ k_ī})` is fault-tolerant for the identity on
   `F_q^{K^{[u]}}`, where `D_in = (C^{[u]}, Enc^{[u]}, 2^{N^{[u]}}|_{≥λ_in})` and
   `D_out = (C^{[u]∖{ī}}, Enc^{[u]∖{ī}}, 2^{N^{[u]∖{ī}}}|_{≥λ_out})`;
2. (upwards) for `λ_out = n_ī² λ_in + 3 n_ī³ λ_run`, the same with `D_in^{⊔ k_ī}` for
   `D_in = (C^{[u]∖{ī}}, Enc^{[u]∖{ī}}, 2^{N^{[u]∖{ī}}}|_{≥λ_in})` and
   `D_out = (C^{[u]}, Enc^{[u]}, 2^{N^{[u]}}|_{≥λ_out})`.
The identity identifies `K^{[u]}` with `[k_ī] × K^{[u]∖{ī}}` by moving coordinate `ī` first
(`Equiv.piSplitAt`), as the paper "pushes the `[k_ī]` factor to the `ī`th position". -/
theorem lemma_3_11 {F : Type} [Field F] [Fintype F] (u : ℕ) (n k : Fin u → ℕ)
    (C : ∀ i, Submodule F (Fin (n i) → F)) (Enc : ∀ i, (Fin (k i) → F) ≃ₗ[F] C i) (ib : Fin u)
    (lamIn lamRun : ℝ) (hin : 0 ≤ lamIn) (hrun : 0 ≤ lamRun) :
    (∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (ein : ((i : Fin u) → Fin (n i)) → N')
        (eout : Fin (k ib) × ((i : {i // i ≠ ib}) → Fin (n i)) → N'),
      UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ 2 * ∏ i, n i ∧
      R.T ≤ n ib ^ 2 + 2 ∧
      IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k n (fun i x => (Enc i x : Fin (n i) → F)), atLeast lamIn⟩
        (DCode.pow (Fin (k ib))
          ⟨tensorEnc (fun i : {i // i ≠ ib} => k i) (fun i => n i)
              (fun i x => (Enc i x : Fin (n i) → F)),
            atLeast ((n ib : ℝ) * lamIn + 3 * (n ib : ℝ) ^ 3 * lamRun)⟩)
        {fun x a κ => x ((Equiv.piSplitAt ib (fun i => Fin (k i))).symm (a, κ))}) ∧
    (∃ (N' : Type) (_ : Fintype N') (R : Circuit F N')
        (ein : Fin (k ib) × ((i : {i // i ≠ ib}) → Fin (n i)) → N')
        (eout : ((i : Fin u) → Fin (n i)) → N'),
      UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ 2 * ∏ i, n i ∧
      R.T ≤ n ib ^ 2 + 2 ∧
      IsFTGadget R ein eout (perStep (atLeast lamRun) R.T)
        (DCode.pow (Fin (k ib))
          ⟨tensorEnc (fun i : {i // i ≠ ib} => k i) (fun i => n i)
              (fun i x => (Enc i x : Fin (n i) → F)), atLeast lamIn⟩)
        ⟨tensorEnc k n (fun i x => (Enc i x : Fin (n i) → F)),
          atLeast ((n ib : ℝ) ^ 2 * lamIn + 3 * (n ib : ℝ) ^ 3 * lamRun)⟩
        {fun x κ => x ((Equiv.piSplitAt ib (fun i => Fin (k i))) κ).1
          ((Equiv.piSplitAt ib (fun i => Fin (k i))) κ).2}) := by sorry

end AdvFaultPCP
