-- Prove2me | Theorems.hex_65.hex_cd.Thm_AdvFTQC_Gadgets_lemma_3_32
-- name    : AdvFTQC.Gadgets.lemma_3_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:42.770771+00:00
-- url     : https://prove2.me/theorems/65cd6908-6e3f-5720-8d7b-55982bd88f37
-- title:
--   Lemma 3.32 — parallel composition of fault-tolerant (mending) gadgets with a common running time
-- statement:
--   For a finite index set ($[m]$ in the paper) let $(\mathcal Q^i,\mathcal E^i_{\rm run},D^i_{\rm in},D^i_{\rm out})$ be a fault-tolerant gadget for $\bar{\mathcal O}_i$ using space $N_i$ and the common time $T\ge1$. Then
--   $$\Big(\mathcal Q=\bigsqcup_i\mathcal Q^i,\ \mathcal E_{\rm run}=\bigsqcup_i\mathcal E^i_{\rm run},\ D_{\rm in}=\bigsqcup_iD^i_{\rm in},\ D_{\rm out}=\bigsqcup_iD^i_{\rm out}\Big)$$
--   is a fault-tolerant gadget for $\bar{\mathcal O}=\bigotimes_i\bar{\mathcal O}_i$ using space $\bigsqcup_iN_i$ and time $T$, where $\bigsqcup_i\mathcal Q^i$ runs the circuits in parallel on disjoint sets of qudits. If every $(\mathcal Q^i,\mathcal E^i_{\rm run},D^i_{\rm in},D^i_{\rm out})$ is mending, so is the composite.
--
--   Differences from the source:
--   - generalization: a postselection ζ ∈ C^M (M = ⊔_i F_q^{m_i}) turns Q into Q[ζ] by replacing the i-th CF* gate by its ζ_i-postselected version (Def. 3.18) → a circuit stores each time step as an arbitrary function of ζ ∈ C^M, M any finite type (Q[ζ]_t = step t ζ); reason: every circuit of Def. 3.18 is an instance (its steps depend on ζ through the CF* gates), so the statement specializes to the source; the argument uses only linearity in the faults and the splitting of ζ by gadget
--   - encoding: N_in ≅ [n_in], N_out ≅ [n_out] (associated isomorphisms); codes on [n]; F_q^{k+k'}; external system of ℓ qudits → embeddings I ↪ N, O ↪ N with the codes on I and O; logical and gauge registers finite types K, K' (K ⊕ K'); external system Fin ℓ; reason: relabelling of qudit sets; same instances
--   - encoding: Enc : F_q^{k+k'} → (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥); |S⟩ = (1/|S|) Σ_{x∈S} |x⟩ (p. 19) → Enc stored as a linear lift enc with Enc(x) = enc x + (C_Z ∩ C_X^⊥); |S⟩ = |S|^{-1/2} Σ_{x∈S} |x⟩; reason: a linear lift always exists and everything depends on it only through the coset; the isometry of p. 22 needs |S|^{-1/2}, and since deviations are defined up to proportionality and linear combinations the normalisation changes no instance
--   - encoding: Init_Z(ρ) = |0⟩⟨0|, Init_X(ρ) = |+⟩⟨+|; ρ' an arbitrary density operator on N ∖ N_in → the linear maps ρ ↦ tr(ρ)|0⟩⟨0|, ρ ↦ tr(ρ)|+⟩⟨+|; ρ' = |0⟩⟨0|; reason: superoperators are linear and the two agree on density operators; Q(ρ) does not depend on ρ' (Def. 3.18)
--   - reading: Def. 3.27: Q is a quantum circuit (Q_1 applies Init_X or Init_Z to every qudit of N ∖ N_in) and D_in, D_out are decorated codes with CSS encoding maps → IsFTGadget includes Q.IsWellFormed (T ≥ 1 and Q[ζ]_1 = Q' ⊗ ⊗_{v∉N_in} Init_{α_v} for every ζ) and the validity of Enc_in, Enc_out; reason: the standing assumptions of Defs. 3.18 and 3.27 are part of the notion; Q_1 is named, so T ≥ 1
--   - reading: E ⊔ [ℓ]-deviation; [ℓ]-deviation (Def. 3.27) → extBad E (Fin ℓ): the bad sets E on the code block and none on the external system; an [ℓ]-deviation has no bad sets; reason: [ℓ] is the unprotected external system (footnote 12), so it contributes no bad sets
--   - reading: Def. 3.27 (mending): 'then Q[F, ζ] ⊗ I_ℓ(σ) … is of the form Q[F] ⊗ I_ℓ(σ) = Σ σ_i' → Q[F, ζ] ⊗ I_ℓ(σ) = Σ σ_i; reason: the sentence first introduces Q[F, ζ] ⊗ I_ℓ(σ), and Lemmas 3.28 and 3.30 write Q[F, ζ]; Q[F] is the same expression with ζ dropped
--   - encoding: i ∈ [m]; the two-fold disjoint union D_1 ⊔ D_2 of Def. 3.26 iterated to ⊔_{i∈[m]} → any finite index type ι; m-fold unions as sigma types (unionCode, parComp, parBad, parOps); reason: relabelling; the iterated two-fold union is the sigma-type union up to reassociation
--   - reading: time T → hypothesis 0 < T; reason: a circuit has a first time step Q_1 (Def. 3.18); for m ≥ 1 this follows from the gadget hypotheses, so the hypothesis only fixes the case m = 0, where no gadget determines T
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 3.32, p. 32

import Mathlib
import Definitions.hex_54.hex_00.Def_AdvFTQC_Gadgets_Composition

open scoped BigOperators Matrix

namespace AdvFTQC.Gadgets

/-- **Lemma 3.32** (Breuckmann–Golowich–Vazirani, arXiv:2608.16857v2, p. 32; parallel
composition). For a finite index set `ι` (the paper's `[m]`) let `(Q^i, E^i_run, D^i_in, D^i_out)`
be a fault-tolerant gadget for `Ō_i` using space `N_i` and the common time `T ≥ 1`. Then
`(⊔_i Q^i, ⊔_i E^i_run, ⊔_i D^i_in, ⊔_i D^i_out)` is a fault-tolerant gadget for `⊗_i Ō_i` using
space `⊔_i N_i` and time `T`; if every `(Q^i, E^i_run, D^i_in, D^i_out)` is mending, so is the
composite. -/
theorem lemma_3_32 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    {N I O M Kin K'in Kout K'out : ι → Type}
    [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (O i)] [∀ i, DecidableEq (O i)]
    [∀ i, Fintype (Kin i)] [∀ i, DecidableEq (Kin i)] [∀ i, Fintype (K'in i)]
    [∀ i, DecidableEq (K'in i)] [∀ i, Fintype (Kout i)] [∀ i, DecidableEq (Kout i)]
    [∀ i, Fintype (K'out i)] [∀ i, DecidableEq (K'out i)]
    (Q : ∀ i, Circuit F (N i) (I i) (O i) (M i) T) (Erun : ∀ i, Set (Finset (N i × Fin T)))
    (Din : ∀ i, DecoratedCode F (I i) (Kin i) (K'in i))
    (Dout : ∀ i, DecoratedCode F (O i) (Kout i) (K'out i))
    (Ob : ∀ i, Set (SupOp F (Kin i) (Kout i)))
    (hT : 0 < T) (hG : ∀ i, IsFTGadget (Q i) (Erun i) (Din i) (Dout i) (Ob i)) :
    IsFTGadget (parComp Q) (parBad Erun) (unionCode Din) (unionCode Dout) (parOps Ob) ∧
      ((∀ i, IsMending (Q i) (Erun i) (Din i) (Dout i) (Ob i)) →
        IsMending (parComp Q) (parBad Erun) (unionCode Din) (unionCode Dout) (parOps Ob)) := by sorry

end AdvFTQC.Gadgets
