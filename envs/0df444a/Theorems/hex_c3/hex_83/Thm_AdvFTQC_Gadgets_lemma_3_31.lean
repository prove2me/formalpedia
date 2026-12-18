-- Prove2me | Theorems.hex_c3.hex_83.Thm_AdvFTQC_Gadgets_lemma_3_31
-- name    : AdvFTQC.Gadgets.lemma_3_31
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:44.713741+00:00
-- url     : https://prove2.me/theorems/c38319f2-9faa-5a04-8eb1-38ebbcab9e9f
-- title:
--   Lemma 3.31 — sequential composition of fault-tolerant gadgets; the composite is mending if the first gadget is
-- statement:
--   Let $N$ be a set of qudits. For $m\in\mathbb N$, $m\ge1$, and $i\in[m]$ let $(\mathcal Q^i,\mathcal E^i_{\rm run},D^i_{\rm in},D^i_{\rm out})$ be a fault-tolerant gadget for $\bar{\mathcal O}_i$ using space $N_i\subseteq N$ and time $T_i$, with $D^i_\alpha=(C^i_\alpha,\mathrm{Enc}^i_\alpha,\Gamma^i_\alpha,\mathcal E^i_\alpha)$. Assume for $i\in[m-1]$: $N^i_{\rm out}=N^{i+1}_{\rm in}$ (the same qudits of $N$, with the same labels), $(C^i_{\rm out},\mathrm{Enc}^i_{\rm out})=(C^{i+1}_{\rm in},\mathrm{Enc}^{i+1}_{\rm in})$, $\Gamma^i_{\rm out}\subseteq\Gamma^{i+1}_{\rm in}$ and $\mathcal E^i_{\rm out}\supseteq\mathcal E^{i+1}_{\rm in}$. View each $\mathcal Q^i$ on $N$ by letting $Q^i_1$ apply $\mathrm{Init}_Z$ to $N\setminus N_i$ and $Q^i_2,\dots,Q^i_{T_i}$ act as the identity there, and let $\mathcal Q^m\circ\dots\circ\mathcal Q^1=(Q^1_1,\dots,Q^1_{T_1},\dots,Q^m_1,\dots,Q^m_{T_m};N^1_{\rm in},N^m_{\rm out})$. Then
--   $$\Big(\mathcal Q=\mathcal Q^m\circ\dots\circ\mathcal Q^1,\ \mathcal E_{\rm run}=\bigsqcup_i\mathcal E^i_{\rm run},\ D^1_{\rm in},\ D^m_{\rm out}\Big)$$
--   is a fault-tolerant gadget for $\bar{\mathcal O}=\bar{\mathcal O}_m\circ\dots\circ\bar{\mathcal O}_1$ using space $N$ and time $T=\sum_iT_i$. Furthermore, if $(\mathcal Q^1,\mathcal E^1_{\rm run},D^1_{\rm in},D^1_{\rm out})$ is mending, then so is $(\mathcal Q,\mathcal E_{\rm run},D^1_{\rm in},D^m_{\rm out})$.
--
--   Differences from the source:
--   - generalization: a postselection ζ ∈ C^M (M = ⊔_i F_q^{m_i}) turns Q into Q[ζ] by replacing the i-th CF* gate by its ζ_i-postselected version (Def. 3.18) → a circuit stores each time step as an arbitrary function of ζ ∈ C^M, M any finite type (Q[ζ]_t = step t ζ); reason: every circuit of Def. 3.18 is an instance (its steps depend on ζ through the CF* gates), so the statement specializes to the source; the argument uses only linearity in the faults and the splitting of ζ by gadget
--   - encoding: N_in ≅ [n_in], N_out ≅ [n_out] (associated isomorphisms); codes on [n]; F_q^{k+k'}; external system of ℓ qudits → embeddings I ↪ N, O ↪ N with the codes on I and O; logical and gauge registers finite types K, K' (K ⊕ K'); external system Fin ℓ; reason: relabelling of qudit sets; same instances
--   - encoding: Enc : F_q^{k+k'} → (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥); |S⟩ = (1/|S|) Σ_{x∈S} |x⟩ (p. 19) → Enc stored as a linear lift enc with Enc(x) = enc x + (C_Z ∩ C_X^⊥); |S⟩ = |S|^{-1/2} Σ_{x∈S} |x⟩; reason: a linear lift always exists and everything depends on it only through the coset; the isometry of p. 22 needs |S|^{-1/2}, and since deviations are defined up to proportionality and linear combinations the normalisation changes no instance
--   - encoding: Init_Z(ρ) = |0⟩⟨0|, Init_X(ρ) = |+⟩⟨+|; ρ' an arbitrary density operator on N ∖ N_in → the linear maps ρ ↦ tr(ρ)|0⟩⟨0|, ρ ↦ tr(ρ)|+⟩⟨+|; ρ' = |0⟩⟨0|; reason: superoperators are linear and the two agree on density operators; Q(ρ) does not depend on ρ' (Def. 3.18)
--   - reading: Def. 3.27: Q is a quantum circuit (Q_1 applies Init_X or Init_Z to every qudit of N ∖ N_in) and D_in, D_out are decorated codes with CSS encoding maps → IsFTGadget includes Q.IsWellFormed (T ≥ 1 and Q[ζ]_1 = Q' ⊗ ⊗_{v∉N_in} Init_{α_v} for every ζ) and the validity of Enc_in, Enc_out; reason: the standing assumptions of Defs. 3.18 and 3.27 are part of the notion; Q_1 is named, so T ≥ 1
--   - reading: E ⊔ [ℓ]-deviation; [ℓ]-deviation (Def. 3.27) → extBad E (Fin ℓ): the bad sets E on the code block and none on the external system; an [ℓ]-deviation has no bad sets; reason: [ℓ] is the unprotected external system (footnote 12), so it contributes no bad sets
--   - reading: Def. 3.27 (mending): 'then Q[F, ζ] ⊗ I_ℓ(σ) … is of the form Q[F] ⊗ I_ℓ(σ) = Σ σ_i' → Q[F, ζ] ⊗ I_ℓ(σ) = Σ σ_i; reason: the sentence first introduces Q[F, ζ] ⊗ I_ℓ(σ), and Lemmas 3.28 and 3.30 write Q[F, ζ]; Q[F] is the same expression with ζ dropped
--   - encoding: m ∈ N gadgets indexed by i ∈ [m] = {1, …, m} → m = n + 1 gadgets indexed by Fin (n + 1) (0-based); reason: D^1_in and D^m_out require m ≥ 1; relabelling of indices
--   - encoding: space N_i ⊆ N; the composite's time steps listed in order → qudit type V i with an embedding ι i : V i ↪ N; time step (i, s) is finSigmaFinEquiv ⟨i, s⟩ in Fin (Σ T_i); reason: relabelling; finSigmaFinEquiv is the order of concatenation
--   - reading: N^i_out = N^{i+1}_in → (Q i).outE.trans (ι i) = (Q (i+1)).inE.trans (ι (i+1)) as labelled embeddings B (i+1) ↪ N; reason: the hypothesis (C^i_out, Enc^i_out) = (C^{i+1}_in, Enc^{i+1}_in) presupposes that the identifications N^i_out ≅ [n] and N^{i+1}_in ≅ [n] (Def. 3.27) agree
--   - encoding: (C^i_out, Enc^i_out) = (C^{i+1}_in, Enc^{i+1}_in) → EncodedCode.Same: equal C_X and C_Z, encoding lifts equal modulo C_Z ∩ C_X^⊥; reason: equality of the coset-valued encoding maps
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 3.31, p. 31

import Mathlib
import Definitions.hex_54.hex_00.Def_AdvFTQC_Gadgets_Composition

open scoped BigOperators Matrix

namespace AdvFTQC.Gadgets

/-- **Lemma 3.31** (Breuckmann–Golowich–Vazirani, arXiv:2608.16857v2, p. 31; sequential
composition). Let `N` be a set of qudits and, for `m = n + 1` and `i ∈ [m]`,
`(Q^i, E^i_run, D^i_in, D^i_out)` a fault-tolerant gadget for `Ō_i` using space `N_i ⊆ N`
(`ι i : V i ↪ N`) and time `T_i`. Assume, for `i ∈ [m − 1]`, `N^i_out = N^{i+1}_in` (the same
qudits of `N` with the same labels `B (i + 1)`), `(C^i_out, Enc^i_out) = (C^{i+1}_in, Enc^{i+1}_in)`,
`Γ^i_out ⊆ Γ^{i+1}_in` and `E^i_out ⊇ E^{i+1}_in`. Then
`(Q^m ∘ ⋯ ∘ Q^1, ⊔_i E^i_run, D^1_in, D^m_out)` is a fault-tolerant gadget for `Ō_m ∘ ⋯ ∘ Ō_1`
using space `N` and time `Σ_i T_i`; and if `(Q^1, E^1_run, D^1_in, D^1_out)` is mending, so is the
composite. -/
theorem lemma_3_31 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
    {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {B K K' : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)] [∀ j, Fintype (K' j)] [∀ j, DecidableEq (K' j)]
    {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ}
    (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i))
    (Erun : ∀ i : Fin (n + 1), Set (Finset (V i × Fin (T i))))
    (Din : ∀ i : Fin (n + 1), DecoratedCode F (B i) (K i) (K' i))
    (Dout : ∀ i : Fin (n + 1), DecoratedCode F (B (i + 1)) (K (i + 1)) (K' (i + 1)))
    (Ob : ∀ i : Fin (n + 1), Set (SupOp F (K i) (K (i + 1))))
    (hG : ∀ i, IsFTGadget (Q i) (Erun i) (Din i) (Dout i) (Ob i))
    (hN : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Q i).outE.trans (ι i) = (Q ⟨i.val + 1, h⟩).inE.trans (ι ⟨i.val + 1, h⟩))
    (hC : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1),
      (Dout i).toEncodedCode.Same (Din ⟨i.val + 1, h⟩).toEncodedCode)
    (hΓ : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Dout i).Γ ⊆ (Din ⟨i.val + 1, h⟩).Γ)
    (hE : ∀ (i : Fin (n + 1)) (h : i.val + 1 < n + 1), (Din ⟨i.val + 1, h⟩).E ⊆ (Dout i).E) :
    IsFTGadget (seqComp ι Q) (seqBad ι Erun) (Din ⟨0, Nat.succ_pos n⟩) (Dout (Fin.last n))
        (chainComp n Ob) ∧
      (IsMending (Q ⟨0, Nat.succ_pos n⟩) (Erun ⟨0, Nat.succ_pos n⟩) (Din ⟨0, Nat.succ_pos n⟩)
          (Dout ⟨0, Nat.succ_pos n⟩) (Ob ⟨0, Nat.succ_pos n⟩) →
        IsMending (seqComp ι Q) (seqBad ι Erun) (Din ⟨0, Nat.succ_pos n⟩) (Dout (Fin.last n))
          (chainComp n Ob)) := by sorry

end AdvFTQC.Gadgets
