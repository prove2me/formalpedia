-- Prove2me | Theorems.hex_8f.hex_3d.Thm_AdvFTQC_LargeAlphabet_lemma_6_16
-- name    : AdvFTQC.LargeAlphabet.lemma_6_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:22.626258+00:00
-- url     : https://prove2.me/theorems/8f3dfc84-a22e-595f-aeb3-b985b7c3fdc5
-- title:
--   Lemma 6.16 — EC, one logical gate step (2a-2h) and EC form a mending fault-tolerant gadget on $\mathcal D'$ (corrected: $I\subseteq[u]$; (d) keeps $\mathcal D'$ only if slice-constant)
-- statement:
--   Let $u,n,k,q$ be as in Theorem 6.1 ($u\ge4$, $n\ge8$, $k\le n/8$, $q=q_0^{\prod_in'_i}$, $q_0\ge n$ a prime power, $n'_i\ge n$), $\mathcal C^*$ suitable for fault tolerance with parameters $(q,u,n,k,d_i=(n/8)^i)$, $\bar b=2\cdot4^u$, $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}]$, and $\lambda_{\min},\lambda_{\max}$ as in (43)-(44). Fix $D_{\rm in}=(C_{\rm in},\mathrm{Enc}_{\rm in},\Gamma_{\rm in},\mathcal E_{\rm in})\in\mathcal D'(q,u,n,k,\lambda_{\rm run})$, so that for some $I\subseteq[u]$ with $|I|\ge u-2$, $(C_{\rm in},\mathrm{Enc}_{\rm in})=\bigsqcup_{j\in[\bar b]\times[k]^{[u]\setminus I}}(C_j,\mathrm{Enc}_{C_j})$ with $(C_j,\mathrm{Enc}_{C_j})\in\mathcal C^I$. Let $\mathcal Q$ be a quantum circuit that performs:
--   1. the error-correction gadget of Lemma 5.2 on every $(C_j,\mathrm{Enc}_{C_j})$;
--   2. one of the following:
--      * (a) for every $j$, the X- or Z-basis initialization gadget (Lemma 5.4, Item 2), or idling;
--      * (b) if $|I|\ge u-1$: for every $j$, the downwards code-switching gadget (Lemma 5.7, Item 1);
--      * (c) if $(C_{\rm in},\mathrm{Enc}_{\rm in})\in\mathcal B_{I;i}$ for some $i\in[u]\setminus I$: for every $j'\in[\bar b]\times[k]^{[u]\setminus(I\cup\{i\})}$, the upwards code-switching gadget (Lemma 5.7, Item 2) on the $k$ codes $j=(j',j'')$; different $j'$ may switch to different codes $(C^i,\mathrm{Enc}_{C^i})\in\mathcal C^i$;
--      * (d) for every $j$ with $(C_j,\mathrm{Enc}_{C_j})=\bigotimes_{i\in I}(C^i_j,\mathrm{Enc}_{C^i_j})$ and $(C^{i\perp}_j,\mathrm{Enc}^\perp_{C^i_j})\in\mathcal C^i$ for $i\in I$ (hence $(C^\perp_j,\mathrm{Enc}^\perp_{C_j})\in\mathcal C^I$ by Lemma 5.10), the $H$ or $H^\dagger$ gadget (Lemma 5.11, Remark 5.12), or idling;
--      * (e) for every $j$, the gadget of Lemma 5.13 inducing a logical $X^{a_j}$ or $Z^{a_j}$, $a_j\in\mathbb F_q^{[k]^I}$;
--      * (f) for disjoint pairs $(j_1,j_2)$ with $(C_{j_1},\mathrm{Enc}_{C_{j_1}})=(C_{j_2},\mathrm{Enc}_{C_{j_2}})$ and $a_{j_1,j_2}\in\mathbb F_q$, the transversal $CX^{a_{j_1,j_2}}$ gadget (Lemma 5.14);
--      * (g) for disjoint triples $(j_1,j_2,j_3)$ satisfying Equation (36) and $a_{j_1,j_2,j_3}\in\mathbb F_q$, the transversal $CCX^{a_{j_1,j_2,j_3}}$ gadget (Lemma 5.16);
--      * (h) for disjoint $J_X,J_Z\subseteq[\bar b]\times[k]^{[u]\setminus I}$ and $f_\alpha:\mathbb F_q^{J_\alpha\times[k]^I}\to\mathbb F_q^{J_\alpha\times[k]^I}$, the gadget of Lemma 5.18 on $\bigsqcup_{j\in J_\alpha}(C_j,\mathrm{Enc}_{C_j})$ inducing $CF_{\alpha,f_\alpha}$;
--
--      and let $(C_{\rm out},\mathrm{Enc}_{\rm out})=\bigsqcup_{j\in[\bar b]\times[k]^{[u]\setminus I'}}(C_j,\mathrm{Enc}_{C_j})\in\mathcal B_{I'}$ be the resulting code;
--   3. the error-correction gadget of Lemma 5.2 on every block of $(C_{\rm out},\mathrm{Enc}_{\rm out})$.
--
--   Let $N'$ be the set of qudits acted on by $\mathcal Q$. Then for every $\lambda_{\rm out}\in[\lambda_{\min},\lambda_{\max}]$, $D_{\rm out}=(C_{\rm out},\mathrm{Enc}_{\rm out},\{|0^{K'}\rangle\langle0^{K'}|\},2^{N_{C_{\rm out}}}|_{\ge\lambda_{\rm out}})\in\mathcal D'(q,u,n,k,\lambda_{\rm run})$ (for choice (d) this is corrected below: every block of $C_{\rm out}$ lies in $\mathcal C^I$, and if $(C_{\rm in},\mathrm{Enc}_{\rm in})\in\mathcal B_{I;i}$ and the choice $H$/$H^\dagger$/idle is the same on the $k$ blocks $(j',j'')$, $j''\in[k]^{\{i\}}$, then $(C_{\rm out},\mathrm{Enc}_{\rm out})\in\mathcal B_{I;i}$). Furthermore, $(\mathcal Q,2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out})$ is a mending fault-tolerant gadget for a set $\bar{\mathcal O}$ of superoperators on $[\bar b]\times[k]^u$ determined by the choice (a single channel except for (h), where it is a set of postselected $CF_*$ gates), using $|N'|\le2(u+2)(4n)^u$, time $T\le30un^2$ and gate set $\mathcal G\subseteq\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*,CF_*\}$.
--
--   **Formalization Note** The statement is one conjunct per choice (a)-(h), each "there is a circuit $\mathcal Q$ … such that for every $\lambda_{\rm out}\in[\lambda_{\min},\lambda_{\max}]$ … mending" (`IsMendingStep`), for (b), (c) also $(C_{\rm out},\mathrm{Enc}_{\rm out})\in\mathcal B'$ (`InBPrime`), and for (d) `InFam` of every new block together with the preservation of `IsBSlice I i` for every direction $i$ along which the choice `dch` is constant. Logical operations: (a) per block $\mathrm{Init}_X$, $\mathrm{Init}_Z$ or identity on each logical qudit (`initOrIdle`); (b), (c) the identity on $[\bar b]\times[k]^u$; (d) per block $H$, $H^\dagger$ or identity (`hadOrIdle`); (e) the Pauli $X^aZ^b$ with $a$ or $b$ zero on each block; (f) the basis permutation adding $a\cdot x_{(j_1,\kappa)}$ to $x_{(j,\kappa)}$ for each target block $j$ with control block $j_1$; (g) adding $a\cdot x_{(j_1,\kappa)}x_{(j_2,\kappa)}$; (h) $\{CF^{\zeta_X}_{X,f_X}\otimes CF^{\zeta_Z}_{Z,f_Z}\otimes I:\zeta_X,\zeta_Z\}$. In (b) every block $j$ is given a factorization into members of the $\mathcal C^i$ and becomes $k$ copies of a product code (with product encoding map) of its factors other than $\bar\imath$; in (c) the $k$ blocks $(j',\cdot)$ share a factorization and the new block $j'$ is a product code of these factors and a new $C^i_{j'}\in\mathcal C^i$; in (d) the new block is a dual encoding (Definition 5.9) of the old one. Pairs and triples are encoded by a map from each target block to its control block(s) and coefficient.
--
--   Differences from the source:
--   - correction: I ⊆ {u} → I ⊆ [u] (I : Finset (Fin u)); reason: typo: the rest of the lemma and Definition 6.15 use I ⊆ [u]
--   - reading: 'Let Q be a quantum circuit that performs the following: …' (Q built from the gadgets of Lemmas 5.2-5.18) → for every choice in Item 2 there exists a circuit Q with the stated gate set, space, time and mending property; reason: the gadgets of Section 5 are themselves existence statements, so the composite circuit is asserted to exist; its construction is the proof
--   - generalization: C^*(q, u, n, k) the family given by (the proof of) Lemma 6.7, fixed for Section 6.3 → any family C^* = (𝒞 i)_i suitable for fault tolerance with parameters (q, u, n, k, d_i = (n/8)^i) (IsSuitableFT 𝒞 (dPar n)); reason: the family of Lemma 6.7 is suitable, so this specializes to the source; Lean cannot name the construction inside a proof, and Section 6.1 introduces Definition 6.5 as the criteria sufficient for the protocol
--   - reading: µ(u, n, d_1), the filling constant of Proposition 3.3 with its absolute exponent η → µ(u, n, d_1) = (u n (n/d_1)^u)^η with d_1 = n/8 real, for every η > 0 with HasFillingBound η; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III and IV)
--   - encoding: D ∈ D'(q, u, n, k, λ_run) → D = dPrime I Cj λ with blocks Cj : [b̄] × [k]^{[u]∖I} → PCode, InBPrime 𝒞 I Cj and λ_min ≤ λ ≤ λ_max; reason: every member of D' has this form (Definition 6.15); blocks carry their own gauge register Fin g
--   - reading: (Cj1, Enc_{Cj1}) = (Cj2, Enc_{Cj2}) in (f), and 'the k codes are equal' in B_{I;i} → PCode.Same: equal gauge size, equal codes, encoding maps equal modulo C_Z ∩ C_X^⊥; reason: encoding maps are coset-valued (Definition 3.10); equality of lifts would be stronger than the source
--   - reading: (b), (c): the codes produced by the switching gadgets ('may switch to different codes (C^i, Enc_{C^i}) ∈ C^i') → quantified data: factorizations of the blocks into members of the C^i, the new factors C^i_{j'} ∈ C^i, and output codes with product encoding maps of the corresponding factors; reason: Lemma 5.7 holds for every product encoding map of the given factors, and the choice of the new factor is part of the choice in Item 2
--   - reading: (d): for every j with duals of the factors in C^i, apply H or H†, or idle → a per-block choice dch j ∈ {H, H†, idle}, the dual-factor condition required for blocks where H or H† is applied, and the new block any dual encoding of the old; reason: idle blocks need no condition; the dual encoding map is unique by Lemma 5.10
--   - reading: (e): the logical Pauli X^{a_j} or Z^{a_j} on block j → the logical Pauli X^a Z^b on [b̄] × [k]^u with a or b zero on every block; reason: per block one of X^{a_j}, Z^{a_j}; on disjoint blocks these commute and their product is X^a Z^b
--   - encoding: disjoint pairs (j1, j2) and triples (j1, j2, j3) with coefficients → a map from each target block to its control block(s) and coefficient, with the disjointness conditions written out; reason: Lean representation of a set of disjoint pairs/triples
--   - reading: gate set G ⊆ {H*, X*, Z*, CX*, CCX*, Init*, CF*}, 'the precise subset of gates used is determined by the choice' → Q uses gate set G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}; reason: the precise subset is not specified in the statement
--   - reading: D_out ∈ D'(q, u, n, k, λ_run) for choices (a)-(c), (e)-(h) → (C_out, Enc_out) ∈ B' (InBPrime) for (b), (c), which with λ_out ∈ [λ_min, λ_max] is membership in D'; reason: for (a), (e)-(h), C_out = C_in, so this holds by hypothesis and is not restated
--   - correction: D_out ∈ D'(q, u, n, k, λ_run) for choice (d) → every new block lies in C^I (InFam), and for every i with (C_in, Enc_in) ∈ B_{I;i} on which the choice H/H†/idle is constant along direction i, (C_out, Enc_out) ∈ B_{I;i} (IsBSlice); with |I| ≥ u − 1 or such an i this is (C_out, Enc_out) ∈ B'; reason: the printed claim is false for |I| = u − 2: take C_in ∈ B_{I;i} with every block equal to a product code C ∈ C^I with C_X ≠ C_Z whose factors have duals in C^i (Lemma 6.7's family, n = 16, k = 2, ℓ_i = 4), and apply H to one block only; the k blocks along either direction outside I then contain C^⊥ ≠ C and C, so C_out lies in no B_{I;i'} and not in B' (DISPROOF.md); the gadget clause is unaffected
--   - encoding: a quantum circuit Q using space |N'| and time T → existential finite qudit type N', postselection coordinates M, time T : ℕ and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for 'there is a circuit' (as in missions I-IV)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 6.16, pp. 72-74

import Mathlib
import Definitions.hex_a0.hex_f9.Def_AdvFTQC_LargeAlphabet_WorkingCodes

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.LargeAlphabet

/-- **Lemma 6.16** (logical gates on the working codes; arXiv:2608.16857v2, pp. 72-74). Let `η > 0`
be an exponent for which Proposition 3.3 holds and `µ(u, n, d_1)` its filling constant. Let
`u, n, k, q` be as in Theorem 6.1 (`u ≥ 4`, `n ≥ 8`, `k ≤ n/8`, `q = q₀^{∏_i n'_i}` with `q₀ ≥ n`
a prime power, `n'_i ≥ n`), `C^*` a family suitable for fault tolerance with parameters
`(q, u, n, k, d_i = (n/8)^i)` (Definition 6.5), and `λ_run ∈ [0, λ̄_run]` with `λ̄_run, λ_min, λ_max`
as in Equations (43)-(44). Fix `D_in ∈ D'(q, u, n, k, λ_run)` (Definition 6.15): for some
`I ⊆ [u]` with `|I| ≥ u − 2`, `(C_in, Enc_in) = ⊔_{j ∈ [b̄] × [k]^{[u]∖I}} (C_j, Enc_{C_j}) ∈ B'`
with `(C_j, Enc_{C_j}) ∈ C^I`, gauge operators `{|0^{K'}⟩⟨0^{K'}|}` and bad sets `2^{N_C}|_{≥λ_in}`,
`λ_in ∈ [λ_min, λ_max]`. Let `Q` be the circuit that runs the error-correction gadget of Lemma 5.2
on every block, then one of the choices (a)-(h) of Item 2, then error correction again, and let
`(C_out, Enc_out)` be the resulting code, `D_out = (C_out, Enc_out, {|0^{K'}⟩⟨0^{K'}|},
2^{N_{C_out}}|_{≥λ_out})`. Then `(C_out, Enc_out) ∈ B'` (so `D_out ∈ D'` for every
`λ_out ∈ [λ_min, λ_max]`), and `Q` uses gate set `G ⊆ {H*, X*, Z*, CX*, CCX*, Init*, CF*}`, space
`|N'| ≤ 2(u + 2)(4n)^u` and time `T ≤ 30un²`, and for every `λ_out ∈ [λ_min, λ_max]`,
`(Q, 2^{N'}|^{⊔T}_{≥λ_run}, D_in, D_out)` is a mending fault-tolerant gadget for the set `Ō` of
superoperators on the logical qudits `[b̄] × [k]^u` determined by the choice:
* (a) per block, the initialization gadget of Lemma 5.4 in the X or Z basis, or idling: `Ō` applies
  `Init_X`, `Init_Z` or the identity to every logical qudit of the block; `C_out = C_in`;
* (b) if `|I| ≥ u − 1`, for `ī ∈ I`, the downwards switching gadget of Lemma 5.7 (Item 1) on every
  block, unencoding the factor `ī`: `Ō` is the identity, and block `j` becomes `k` copies of a
  product code of its other factors with a product encoding map;
* (c) if `(C_in, Enc_in) ∈ B_{I;i}`, `i ∉ I`, the upwards switching gadget of Lemma 5.7 (Item 2) on
  the `k` equal blocks `(j', j'')`, `j'' ∈ [k]^{{i}}`, for every `j'`, encoding a new factor
  `C^i_{j'} ∈ C^i` (which may depend on `j'`): `Ō` is the identity;
* (d) per block `j` whose factors `C^i_j` have duals in `C^i`, the `H` or `H†` gadget of Lemma 5.11
  (Remark 5.12), or idling: `Ō` applies `H`, `H†` or the identity to every logical qudit of the
  block, and block `j` becomes `(C_j^⊥, Enc_{C_j}^⊥)` (or stays). Every new block lies in `C^I`
  (so `(C_out, Enc_out) ∈ B_I`, and `∈ B'` when `|I| ≥ u − 1`), and if `(C_in, Enc_in) ∈ B_{I;i}`
  and the choice "H/H† or idle" is the same on the `k` blocks `(j', j'')`, `j'' ∈ [k]^{{i}}`, then
  `(C_out, Enc_out) ∈ B_{I;i}`. (Corrected: the paper claims `D_out ∈ D'` for every choice; for
  `|I| = u − 2` and `H` applied to a single block of a non-self-dual code the output lies in no
  `B_{I;i}`, hence not in `B'`.);
* (e) per block, the gadget of Lemma 5.13 applying a logical `X^{a_j}` or `Z^{a_j}`: `Ō` is the Pauli
  `X^a Z^b` with `a` or `b` zero on each block;
* (f) for disjoint pairs of equal blocks `(j₁, j)`, the transversal `CX^{a}` gadget of Lemma 5.14
  (control block `j₁`, target block `j`, coefficient `a`);
* (g) for disjoint triples of blocks `(j₁, j₂, j)` satisfying Equation (36), the transversal
  `CCX^{a}` gadget of Lemma 5.16 (controls `j₁, j₂`, target `j`);
* (h) for disjoint sets of blocks `J_X, J_Z` and functions `f_α` on the logical qudits of `J_α`, the
  gadget of Lemma 5.18: `Ō` is the set of postselected gates `CF^{ζ_X}_{X,f_X} ⊗ CF^{ζ_Z}_{Z,f_Z}`. -/
theorem lemma_6_16 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u n k : ℕ) (hu : 4 ≤ u) (hn : 8 ≤ n) (hk : 8 * k ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀)
    (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i) (hq : Fintype.card F = q₀ ^ ∏ i, n' i)
    (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty)) (h𝒞 : IsSuitableFT 𝒞 (dPar n))
    (lamRun : ℝ) (hRun₀ : 0 ≤ lamRun) (hRun : lamRun ≤ lamBarRun η u n)
    (I : Finset (Fin u)) (Cin : JIdx u k I → PCode F ↥I n k) (hCin : InBPrime 𝒞 I Cin)
    (lamIn : ℝ) (hIn₁ : lamMin η u n lamRun ≤ lamIn) (hIn₂ : lamIn ≤ lamMax u n) :
    -- (a) initialization or idling
    (∀ α : JIdx u k I → Option Bool,
      IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
        (30 * u * n ^ 2) (dPrime I Cin lamIn) (dPrime I Cin) {initOrIdle I α}) ∧
    -- (b) downwards code switching in the direction `ī`
    (∀ ib : Fin u, ib ∈ I → u - 1 ≤ I.card →
      ∀ Fct : JIdx u k I → ↥I → EncodedCode F (Fin n) (Fin k) Empty,
      (∀ j, (∀ i, Fct j i ∈ 𝒞 i.1) ∧ IsProductEncoding (Fct j) (Cin j).code) →
      ∀ Cs : JIdx u k I → PCode F ↥(I.erase ib) n k,
      (∀ j, IsProductEncoding (fun i : ↥(I.erase ib) => Fct j ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
        (Cs j).code) →
      InBPrime 𝒞 (I.erase ib)
          (fun j' => Cs (restrictIdx (fun _ hi h' => hi (Finset.mem_of_mem_erase h')) j')) ∧
        IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
          (30 * u * n ^ 2) (dPrime I Cin lamIn)
          (dPrime (I.erase ib)
            (fun j' => Cs (restrictIdx (fun _ hi h' => hi (Finset.mem_of_mem_erase h')) j')))
          {LinearMap.id}) ∧
    -- (c) upwards code switching in the direction `i`
    (∀ i : Fin u, IsBSlice I i Cin →
      ∀ Fct : JIdx u k (insert i I) → ↥I → EncodedCode F (Fin n) (Fin k) Empty,
      (∀ j' i', Fct j' i' ∈ 𝒞 i'.1) →
      (∀ j : JIdx u k I, IsProductEncoding
        (Fct (restrictIdx (fun _ hi h' => hi (Finset.mem_insert_of_mem h')) j)) (Cin j).code) →
      ∀ Cnew : JIdx u k (insert i I) → EncodedCode F (Fin n) (Fin k) Empty,
      (∀ j', Cnew j' ∈ 𝒞 i) →
      ∀ Cu : JIdx u k (insert i I) → PCode F ↥(insert i I) n k,
      (∀ j', IsProductEncoding
        (fun i' : ↥(insert i I) => if h : i'.1 ∈ I then Fct j' ⟨i'.1, h⟩ else Cnew j')
        (Cu j').code) →
      InBPrime 𝒞 (insert i I) Cu ∧
        IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
          (30 * u * n ^ 2) (dPrime I Cin lamIn) (dPrime (insert i I) Cu) {LinearMap.id}) ∧
    -- (d) logical `H` or `H†` (or idling) per block
    (∀ (dch : JIdx u k I → Option Bool)
      (Dd : ∀ j, EncodedCode F (↥I → Fin n) (↥I → Fin k) (Fin (Cin j).g)),
      (∀ j, dch j ≠ none →
        (∃ Fct : ↥I → EncodedCode F (Fin n) (Fin k) Empty,
          (∀ i, Fct i ∈ 𝒞 i.1 ∧ ∃ D' ∈ 𝒞 i.1, IsDualEncoding (Fct i) D') ∧
            IsProductEncoding Fct (Cin j).code) ∧
        IsDualEncoding (Cin j).code (Dd j)) →
      ((∀ j, InFam 𝒞 Subtype.val
          (if dch j = none then Cin j else (⟨(Cin j).g, Dd j⟩ : PCode F ↥I n k)).code) ∧
        ∀ i : Fin u, IsBSlice I i Cin →
          (∀ j₁ j₂ : JIdx u k I, j₁.1 = j₂.1 →
            (∀ i' : {i' // i' ∉ I}, i'.1 ≠ i → j₁.2 i' = j₂.2 i') →
            (dch j₁ = none ↔ dch j₂ = none)) →
          IsBSlice I i (fun j => if dch j = none then Cin j else ⟨(Cin j).g, Dd j⟩)) ∧
        IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
          (30 * u * n ^ 2) (dPrime I Cin lamIn)
          (dPrime I (fun j => if dch j = none then Cin j else ⟨(Cin j).g, Dd j⟩))
          {hadOrIdle I dch}) ∧
    -- (e) logical Paulis `X^{a_j}` or `Z^{a_j}` per block
    (∀ a b : Lg u k → F,
      (∀ j : JIdx u k I, (∀ x, blockOf I x = j → a x = 0) ∨ (∀ x, blockOf I x = j → b x = 0)) →
      IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
        (30 * u * n ^ 2) (dPrime I Cin lamIn) (dPrime I Cin)
        {sandwich (pauli a b) (pauli a b)ᴴ}) ∧
    -- (f) transversal `CX^{a}` on disjoint pairs of equal blocks
    (∀ ctrl : JIdx u k I → Option (JIdx u k I × F),
      (∀ j j₁ a, ctrl j = some (j₁, a) → j₁ ≠ j ∧ ctrl j₁ = none ∧ (Cin j₁).Same (Cin j) ∧
        ∀ j' a', ctrl j' = some (j₁, a') → j' = j) →
      IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
        (30 * u * n ^ 2) (dPrime I Cin lamIn) (dPrime I Cin)
        {sandwich (basisMapOp (cxBlocks I ctrl)) (basisMapOp (cxBlocks I ctrl))ᴴ}) ∧
    -- (g) transversal `CCX^{a}` on disjoint triples of blocks satisfying Equation (36)
    (∀ ctrl3 : JIdx u k I → Option (JIdx u k I × JIdx u k I × F),
      (∀ j j₁ j₂ a, ctrl3 j = some (j₁, j₂, a) →
        j₁ ≠ j ∧ j₂ ≠ j ∧ j₁ ≠ j₂ ∧ ctrl3 j₁ = none ∧ ctrl3 j₂ = none ∧
        IsMultiplicativeTriple (Cin j₁).code (Cin j₂).code (Cin j).code ∧
        ∀ j' j₁' j₂' a', ctrl3 j' = some (j₁', j₂', a') → j' ≠ j →
          j₁' ≠ j₁ ∧ j₁' ≠ j₂ ∧ j₂' ≠ j₁ ∧ j₂' ≠ j₂) →
      IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
        (30 * u * n ^ 2) (dPrime I Cin lamIn) (dPrime I Cin)
        {sandwich (basisMapOp (ccxBlocks I ctrl3)) (basisMapOp (ccxBlocks I ctrl3))ᴴ}) ∧
    -- (h) postselected classical function gates on disjoint sets of blocks
    (∀ JX JZ : Finset (JIdx u k I), Disjoint JX JZ →
      ∀ (fX : ({x : Lg u k // blockOf I x ∈ JX} → F) → ({x : Lg u k // blockOf I x ∈ JX} → F))
        (fZ : ({x : Lg u k // blockOf I x ∈ JZ} → F) → ({x : Lg u k // blockOf I x ∈ JZ} → F)),
      IsMendingStep lamRun (lamMin η u n lamRun) (lamMax u n) (2 * (u + 2) * (4 * n) ^ u)
        (30 * u * n ^ 2) (dPrime I Cin lamIn) (dPrime I Cin)
        {O | ∃ ζX ζZ, O = placeSup (Function.Embedding.subtype _) (AdvFTQC.ErrorCorrection.cfOn true fX ζX) ∘ₗ
          placeSup (Function.Embedding.subtype _) (AdvFTQC.ErrorCorrection.cfOn false fZ ζZ)}) := by sorry

end AdvFTQC.LargeAlphabet
