-- Prove2me | Theorems.hex_bf.hex_09.Thm_AdvFTQC_AlphabetReduction_claim_7_12
-- name    : AdvFTQC.AlphabetReduction.claim_7_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:32.493938+00:00
-- url     : https://prove2.me/theorems/bf099fb8-2cf2-55bf-9991-0091e5f7e217
-- title:
--   Claim 7.12 — the state after step $T_1+3$ is a combination of $(P\circ\mathrm{Enc}^{\sqcup\bar b}\circ\bar{\mathcal O}[\bar\zeta']\circ\bar L)\otimes I_\ell(\rho)$ (corrected: Def. 7.8's $2^S$)
-- statement:
--   **Setting** (the proof of Lemma 7.9, Item 2, pp. 92-97): the hypotheses of Lemma 7.9 and Definition 7.6.
--   * $D=(C(q,u,n,k,K),\mathrm{Enc},\cdot)$ with $C(q,u,n,k,K)=C_0|_K$ and $|K|=\kappa$.
--   * $G=CF_{Z,f}$ on $\bar b$ qudits, $B_{\rm in}\subseteq[\bar b]$, and $x_{\min}$ satisfying (54)-(55).
--   * After the reductions of the proof, $\sigma$ is a Pauli $\mathcal E'_{\rm in}$-deviation $\sigma=(P\otimes I_\ell)(\mathrm{Enc}^{\sqcup\bar b}\otimes I_\ell(\rho))$. Here $P$ is a Pauli superoperator on the code qudits whose support avoids $\bigsqcup_b\mathcal E_{{\rm in},b}$, with $\mathcal E_{{\rm in},b}=2^{[n]^u}|_{\ge\lambda_{\max}}$ for $b\in B_{\rm in}$ and $\emptyset$ otherwise.
--   * The postselection of the $CF_{Z,F}$ gate is a product $\zeta=\zeta_1\otimes\cdots\otimes\zeta_{\bar b}$.
--
--   In addition:
--   * $T$ and $\lambda_{\rm run}\in[0,\bar\lambda_{\rm run}]$ satisfy (58).
--   * $\mathcal Q_1$, $\mathcal Q_2$ are the gadgets of Definition 7.6, Item 2: as given by Theorem 6.1 uniformly in $\lambda_{\rm run}$, with inputs and outputs $N_1$, using gate set $\mathcal G$, and $T_1+T_2+3\le T$.
--   * $\mathrm{Enc}_0$ and $f$ are as in Claim 7.11, and $\mathcal Q$ is the circuit of Definition 7.6, Item 2.
--   * $B_{\rm run}\subseteq[\bar b]$ and $\lambda_{{\rm run},b}\in[0,\lambda_{\rm run}]$; $F$ is an $\mathcal E'_{\rm run}$-avoiding Pauli fault (Definition 7.8).
--   * $\zeta$ is a postselection for $\mathcal Q$ whose restriction to the $CF_{Z,F}$ gate is $\zeta_1\otimes\cdots\otimes\zeta_{\bar b}$.
--   * $\bar L$ is as in Claim 7.10.
--
--   Let $\sigma_1$ be the state of the qudits $N_1^{\sqcup\bar b}$ (and $[\ell]$) after time step $T_1+3$ of $\mathcal Q[F,\zeta]\otimes I_\ell$ on input $\sigma$. Then $\sigma_1$ is a linear combination of states $(P\circ\mathrm{Enc}^{\sqcup\bar b}\circ\bar{\mathcal O}[\bar\zeta']\circ\bar L)\otimes I_\ell(\rho)$ (68), where:
--   * $\bar\zeta'\in\mathbb C^{\mathbb F_{q'}^{\bar b}}$ are postselections;
--   * $P$ are $\mathcal E_1$-avoiding Paulis on $N_1^{\sqcup\bar b}$, with $\mathcal E_1=\bigsqcup_b\mathcal E'_{1,b}$;
--   * $\mathcal E'_{1,b}=2^{N_1}|_{\ge\lambda_{\min}(u,n,\lambda_{{\rm run},b})+(T_1+4)\lambda_{{\rm run},b}}$ for $b\in B_{\rm run}$, and $\emptyset$ otherwise.
--
--   Differences from the source:
--   - reading: q, u, n, k, λ_run as in Theorem 6.1 (standing assumptions of Definitions 6.4 and 7.6) → u ≥ 4, n ≥ 8, k = ⌊n/8⌋, q = q₀^{∏ n'_i} with q₀ ≥ n a prime power and n'_i ≥ n, λ_run ∈ [0, λ̄_run]; reason: Definition 7.6 uses D(q, u, n, k, λ_run) of Definition 6.4, which is defined for the parameters of Theorem 6.1
--   - generalization: C(q, u, n, k, K) the codes of Theorem 6.1 (Definition 6.9 applied to the family of Lemma 6.7) → C₀|_K (restrictCode C₀ K) for any family 𝒞 suitable for fault tolerance with parameters (q, u, n, ⌊n/8⌋, d_i = (n/8)^i) and any C₀ ∈ C^{[u]}; reason: the family of Lemma 6.7 is suitable, so this specializes to the source; mission V states Section 6.3 the same way, and Lean cannot name the construction inside a proof
--   - reading: µ(u, n, d_1) and λ̄_run, η_min, λ_min of Theorem 6.1 with the absolute exponent η of Proposition 3.3 → every η > 0 with HasFillingBound η, quantified first; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III-V)
--   - reading: a Pauli E'_in ⊔ [ℓ]-deviation σ of Enc^{⊔b̄} ⊗ I_ℓ(ρ) (after the reduction of the proof) → σ = (P ⊗ I_ℓ)(Enc^{⊔b̄} ⊗ I_ℓ(ρ)) for a Pauli superoperator P on the code qudits with ⊔_b E_{in,b}-avoiding support; reason: the proof writes σ' with σ'_{x,x'} = ρ'_{x,x'} (p. 93), i.e. no error on the external system; mission I's encoding of E ⊔ [ℓ] would also allow Paulis on [ℓ], for which the claimed form (· ⊗ I_ℓ)(ρ) cannot hold
--   - encoding: ζ = ζ_1 ⊗ ⋯ ⊗ ζ_b̄ (the restricted postselection, after decomposing it into product postselections) → ζ(y) = ∏_b ζ_b(y|_b) for given ζ_b ∈ C^{F_q^{N₀}}; reason: literal
--   - correction: Definition 7.8: E_{run,b} = 2^S for b ∉ B_run (in E'_run) → the nonempty subsets of S (no fault inside S); reason: 2^S contains ∅, so no fault would be E'_run-avoiding; see the SmoothMending item and DISPROOF.md
--   - encoding: L̄ as in Claim 7.10 → a hypothesis L̄ (Pauli, supported off B_in) satisfying Claim 7.10's identity for some ζ̄; reason: the claim is stated for the object Claim 7.10 provides
--   - encoding: the state σ₁ of the qudits N₁^{⊔b̄} following time step T₁ + 3 → ptraceTo onto N₁^{⊔b̄} ⊔ [ℓ] of Q.partialRun F ζ (Fin ℓ) (T₁ + 3) σ; reason: the state of a set of qudits is the partial trace over the others
--   - encoding: Q₁, Q₂ the gadgets of Theorem 6.1 in Definition 7.6 → any Q₁, Q₂ with IsUniformMending, gate set G and inputs/outputs N₁; reason: Definition 7.6's gadgets are a choice among these; the proof uses only these properties
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 7.12, pp. 95-97

import Mathlib
import Definitions.hex_b7.hex_3e.Def_AdvFTQC_AlphabetReduction_SmoothMending

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Claim 7.12** (in the proof of Lemma 7.9, Item 2; arXiv:2608.16857v2, p. 95).
Setting of the proof of Lemma 7.9, Item 2 (pp. 92-94), with the hypotheses of Lemma 7.9 and
Definition 7.6: `D = (C(q, u, n, k, K), Enc, ·)` with `C(q, u, n, k, K) = C₀|_K`, `|K| = κ`,
`G = CF_{Z,f}` on `b̄` qudits, `B_in ⊆ [b̄]`, `x_min` satisfying (54)-(55). After the reduction of the
proof, `σ = P ∘ Enc^{⊔b̄} ⊗ I_ℓ(ρ)` is a Pauli `E'_in ⊔ [ℓ]`-deviation, with `P` a Pauli superoperator on
the code qudits `N₀^{⊔b̄}` (identity on the external system, as in the proof's `σ'_{x,x'} = ρ'_{x,x'}`)
whose support is `⊔_b E_{in,b}`-avoiding (`E_{in,b} = 2^{[n]^u}|_{≥λ_max}` for `b ∈ B_in`, `∅`
otherwise), and the postselection of the `CF_{Z,F}` gate is a product `ζ = ζ_1 ⊗ ⋯ ⊗ ζ_{b̄}`.
Let `T`, `λ_run ∈ [0, λ̄_run]` satisfy (58), let `Q₁`, `Q₂` be the gadgets of Definition 7.6, Item 2
(as given by Theorem 6.1, uniformly in `λ_run`, with inputs and outputs `N₁`, using gate set `G`),
`T₁ + T₂ + 3 ≤ T`, `Enc₀` and `f` as in Claim 7.11, and `Q = Q_{G,D_in,D_out,T}` the circuit of
Definition 7.6, Item 2. Let `B_run ⊆ [b̄]`, `λ_{run,b} ∈ [0, λ_run]`, `F` an `E'_run`-avoiding Pauli fault
(Definition 7.8) and `ζ` a postselection for `Q` whose restriction to the `CF_{Z,F}` gate is
`ζ_1 ⊗ ⋯ ⊗ ζ_{b̄}`, and `L̄` as in Claim 7.10. Then the state `σ₁` of the qudits `N₁^{⊔b̄}` (and `[ℓ]`)
after time step `T₁ + 3` of `Q[F, ζ] ⊗ I_ℓ` on input `σ` is a linear combination of states
`(P ∘ Enc^{⊔b̄} ∘ Ō[ζ̄'] ∘ L̄) ⊗ I_ℓ(ρ)` (68) for `E₁`-avoiding Paulis `P` on `N₁^{⊔b̄}` and postselections
`ζ̄' ∈ C^{F_{q'}^{b̄}}`, where `E₁ = ⊔_b E'_{1,b}`, `E'_{1,b} = 2^{N₁}|_{≥λ_min(u,n,λ_{run,b}) + (T₁+4)λ_{run,b}}`
for `b ∈ B_run` and `∅` otherwise. -/
theorem claim_7_12 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
    [Algebra F F'] (u n : ℕ) (hu : 4 ≤ u) (hn : 8 ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀) (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i)
    (hF : Fintype.card F = q₀ ^ ∏ i, n' i) (κ : ℕ) (hF' : Fintype.card F' = Fintype.card F ^ κ)
    (hκ : (κ : ℝ) ≤ (((n / 8 : ℕ) : ℝ) ^ u) ^ ((1 : ℝ) / 3) / 4)
    (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin (n / 8)) Empty)) (hsuit : IsSuitableFT 𝒞 (dPar n))
    (K₀' : Type) [Fintype K₀'] [DecidableEq K₀']
    (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin (n / 8)) K₀') (hC₀ : InFam 𝒞 id C₀)
    (K : Finset (Fin u → Fin (n / 8))) (hK : K.card = κ) (φ : (↥K → F) ≃ₗ[F] F')
    (b : ℕ) (Bin : Finset (Fin b))
    (xmin : ((Fin u → Fin n) → F) → (↥K → F)) (hxmin : IsXmin (restrictCode C₀ K) xmin)
    (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F ((Σ _ : Fin b, ↥K) ⊕ Fin ℓ))
    (P : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, Fin u → Fin n) (Σ _ : Fin b, Fin u → Fin n)) (hP : AdvFTQC.Gadgets.IsPauliSup P)
    (hPa : IsAvoiding (blockBad b Bin fun _ => lamMax u n) (AdvFTQC.Gadgets.supSupp P))
    (ζs : Fin b → ((Fin u → Fin n) → F) → ℂ)
    (f : (Fin b → F') → (Fin b → F')) (Enc0 : (↥K → F) →ₗ[F] ((Fin u → Fin n) → F))
    (hEnc0 : IsEnc0 (restrictCode C₀ K) Enc0)
    (T : ℕ) (lamRun : ℝ) (hlam0 : 0 ≤ lamRun) (hlam : lamRun ≤ lamBarRun η u n)
    (h58 : lamMin η u n lamRun + T * lamRun ≤ lamMax u n)
    (A₁ : Type) [Fintype A₁] [DecidableEq A₁] (M₁ M₂ : Type) (T₁ T₂ : ℕ)
    (Q₁ : Circuit F ((Fin u → Fin n) ⊕ A₁) (Fin u → Fin n) (Fin u → Fin n) M₁ T₁)
    (Q₂ : Circuit F ((Fin u → Fin n) ⊕ A₁) (Fin u → Fin n) (Fin u → Fin n) M₂ T₂)
    (hT : T₁ + T₂ + 3 ≤ T)
    (hQ₁in : Q₁.inE = Function.Embedding.inl) (hQ₁out : Q₁.outE = Function.Embedding.inl)
    (hQ₂in : Q₂.inE = Function.Embedding.inl) (hQ₂out : Q₂.outE = Function.Embedding.inl)
    (hQ₁G : Q₁.UsesGateSet IsGateG) (hQ₂G : Q₂.UsesGateSet IsGateG)
    (hQ₁ : IsUniformMending Q₁ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
      (fun l => simCode C₀ K (lamMin η u n l)) {AdvFTQC.Gadgets.initZ ↥K})
    (hQ₂ : IsUniformMending Q₂ (lamBarRun η u n) (simCode C₀ K (lamMax u n))
      (fun l => simCode C₀ K (lamMin η u n l)) {LinearMap.id})
    (Brun : Finset (Fin b)) (lamB : Fin b → ℝ) (hlamB : ∀ i, 0 ≤ lamB i ∧ lamB i ≤ lamRun)
    (Fa : Fin T → AdvFTQC.Gadgets.SupOp F (CFQudits b (Fin u → Fin n) A₁) (CFQudits b (Fin u → Fin n) A₁))
    (hFaP : IsPauliFault Fa) (hFa : IsAvoidingFault (smoothRunBad b T₁ T₂ T Brun lamB) Fa)
    (ζ : CFPost F b (Fin u → Fin n) M₁ M₂ → ℂ)
    (hζ : ∀ y, ζ (Sum.inl y) = ∏ i, ζs i (fun v => y ⟨i, v⟩))
    (ζb : ((Σ _ : Fin b, ↥K) → F) → ℂ) (Lb : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, ↥K) (Σ _ : Fin b, ↥K))
    (hLb : AdvFTQC.Gadgets.IsPauliSup Lb) (hLbsupp : AdvFTQC.Gadgets.supSupp Lb ⊆ Finset.univ.filter (fun p => p.1 ∉ Bin))
    (h710 : ∃ c : ℂ, AdvFTQC.Gadgets.tensorId (cfZMap (xminPow b xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
      c • AdvFTQC.Gadgets.tensorId (cfZMap id ζb ∘ₗ Lb) (Fin ℓ) ρ) :
    ptraceTo ((n1Emb b).sumMap (Function.Embedding.refl (Fin ℓ)))
        ((cfCircuit b (cfMap b Enc0 φ f xmin) Q₁ Q₂ T).partialRun Fa ζ (Fin ℓ) (T₁ + 3)
          (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1))) ∈
      Submodule.span ℂ {τ | ∃ (P' : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, Fin u → Fin n) (Σ _ : Fin b, Fin u → Fin n))
        (ζ' : (Fin b → F') → ℂ), AdvFTQC.Gadgets.IsPauliSup P' ∧
        IsAvoiding (blockBad b Brun fun i => lamMin η u n (lamB i) + (T₁ + 4) * lamB i)
          (AdvFTQC.Gadgets.supSupp P') ∧
        τ = AdvFTQC.Gadgets.tensorId P' (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ)
          (AdvFTQC.Gadgets.tensorId (cfLogical φ b f ζ' ∘ₗ Lb) (Fin ℓ) ρ) 1)} := by sorry

end AdvFTQC.AlphabetReduction
