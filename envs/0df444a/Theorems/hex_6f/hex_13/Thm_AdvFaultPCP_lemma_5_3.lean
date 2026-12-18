-- Prove2me | Theorems.hex_6f.hex_13.Thm_AdvFaultPCP_lemma_5_3
-- name    : AdvFaultPCP.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:51.299315+00:00
-- url     : https://prove2.me/theorems/6f133b5f-5a58-5f9b-90f1-11fad24c1b2f
-- title:
--   Lemma 5.3: every q-ary gate is simulated exactly through φ by an r-ary circuit of time κ³
-- statement:
--   Let $r$ be a prime power, $\kappa\in\mathbb N$, $q=r^\kappa$, and $\phi:\mathbb F_r^\kappa\to\mathbb F_q$ an $\mathbb F_r$-linear isomorphism. For every gate $G\in\mathcal G=\{\mathrm{Init},\mathrm{Term},X^*,CX^*,CCX^*\}$ over $q$-ary dits there is a circuit $\mathcal R=\mathcal R_G$ using gate set $\mathcal G$ over $r$-ary dits, space $|N|=\kappa\max\{m_{in},m_{out}\}$ and time $T=\kappa^3$, with $\kappa m_{in}$ input and $\kappa m_{out}$ output dits, such that $\phi^{\sqcup m_{out}}\circ\mathcal R=G\circ\phi^{\sqcup m_{in}}$.
--
--   Differences from the source:
--   - encoding: F_q ⊇ F_r with q = r^κ → [Algebra Fr Fq] and |F_q| = |F_r|^κ; reason: a degree-κ extension; φ is F_r-linear for this module structure
--   - encoding: dits of R_G, input and output dits → Fin (max m_in m_out) × Fin κ; inputs the rows < m_in, outputs the rows < m_out; reason: the paper's [κ] × [max] layout (p. 55)
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - reading: R uses gate set G (each layer a direct product of gates of G) → UsesGateSet allows identity gates in addition to G; reason: p. 16: every dit is acted on in every timestep, idling dits by identity gates; the paper's circuits for {Init, Term, CX^*} (e.g. R_A, Definition 2.12) idle dits
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 5.3, p. 54

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_13.hex_45.Def_AdvFaultPCP_AlphabetSim

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 5.3 (reduce alphabet size; arXiv:2608.16860v1, p. 54). Let `r` be a prime power,
`κ ∈ ℕ`, `q = r^κ`, and `ϕ : F_r^κ ≃ F_q` an `F_r`-linear isomorphism. For every gate
`G ∈ {Init, Term, X^*, CX^*, CCX^*}` over `q`-ary dits there is a circuit `R_G` using gate set
`{Init, Term, X^*, CX^*, CCX^*}` over `r`-ary dits, space `|N| = κ · max{m_in, m_out}` (dits
`[max{m_in, m_out}] × [κ]`) and time `T = κ³`, with `κ m_in` input dits `[m_in] × [κ]` and
`κ m_out` output dits `[m_out] × [κ]`, such that `ϕ^{⊔ m_out} ∘ R_G = G ∘ ϕ^{⊔ m_in}`
(Equation (43)). `F_q` is an extension of `F_r` of degree `κ` (`[Algebra Fr Fq]`,
`|F_q| = |F_r|^κ`). -/
theorem lemma_5_3 (Fr Fq : Type) [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    (κ : ℕ) (hq : Fintype.card Fq = Fintype.card Fr ^ κ) (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq)
    (g : Gate Fq) (hg : g ∈ stdGates Fq) :
    ∃ R : Circuit Fr (Fin (max g.nIn g.nOut) × Fin κ),
      UsesGateSet R (stdGates Fr) ∧ R.T = κ ^ 3 ∧
      ImplementsUnder ϕ g R (fun p => (Fin.castLE (le_max_left _ _) p.1, p.2))
        (fun p => (Fin.castLE (le_max_right _ _) p.1, p.2)) := by sorry

end AdvFaultPCP
