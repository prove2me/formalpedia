-- Prove2me | Theorems.hex_c5.hex_e1.Thm_AdvFTQC_AlphabetReduction_claim_7_11
-- name    : AdvFTQC.AlphabetReduction.claim_7_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:04:32.284655+00:00
-- url     : https://prove2.me/theorems/c5e1dbb4-dcc4-5770-b5db-02ebff0b880c
-- title:
--   Claim 7.11 — $CF^\zeta_{Z,F}\otimes I_\ell(\sigma)\propto((\mathrm{Enc}_0)^{\sqcup\bar b}\circ\bar{\mathcal O}[\bar\zeta]\circ\bar L)\otimes I_\ell(\rho)$ (in the proof of Lemma 7.9)
-- statement:
--   **Setting** (the proof of Lemma 7.9, Item 2, pp. 92-97): the hypotheses of Lemma 7.9 and Definition 7.6.
--   * $D=(C(q,u,n,k,K),\mathrm{Enc},\cdot)$ with $C(q,u,n,k,K)=C_0|_K$ and $|K|=\kappa$.
--   * $G=CF_{Z,f}$ on $\bar b$ qudits, $B_{\rm in}\subseteq[\bar b]$, and $x_{\min}$ satisfying (54)-(55).
--   * After the reductions of the proof, $\sigma$ is a Pauli $\mathcal E'_{\rm in}$-deviation $\sigma=(P\otimes I_\ell)(\mathrm{Enc}^{\sqcup\bar b}\otimes I_\ell(\rho))$. Here $P$ is a Pauli superoperator on the code qudits whose support avoids $\bigsqcup_b\mathcal E_{{\rm in},b}$, with $\mathcal E_{{\rm in},b}=2^{[n]^u}|_{\ge\lambda_{\max}}$ for $b\in B_{\rm in}$ and $\emptyset$ otherwise.
--   * The postselection of the $CF_{Z,F}$ gate is a product $\zeta=\zeta_1\otimes\cdots\otimes\zeta_{\bar b}$.
--
--   Let $f:\mathbb F_{q'}^{\bar b}\to\mathbb F_{q'}^{\bar b}$, let $\mathrm{Enc}_0$ be linear with $\mathrm{Enc}_0(x)\in\mathrm{Enc}(x)$, and let $F$ be the function (56). Let $\bar\zeta$, $\bar L$ be as in Claim 7.10, satisfying its conclusion. Write $\bar\zeta$ also for $\phi^{\sqcup\bar b}(\bar\zeta)\in\mathbb C^{\mathbb F_{q'}^{\bar b}}$ and $\mathrm{Enc}_0$ for the isometry $|x\rangle\langle x'|\mapsto|\mathrm{Enc}_0(x)\rangle\langle\mathrm{Enc}_0(x')|$. Then $CF^\zeta_{Z,F}\otimes I_\ell(\sigma)\propto((\mathrm{Enc}_0)^{\sqcup\bar b}\circ\bar{\mathcal O}[\bar\zeta]\circ\bar L)\otimes I_\ell(\rho)$, with $\bar{\mathcal O}[\bar\zeta]=(\phi^{-1})^{\sqcup\bar b}\circ CF^{\bar\zeta}_{Z,f}\circ\phi^{\sqcup\bar b}$.
--
--   Differences from the source:
--   - reading: q, u, n, k, λ_run as in Theorem 6.1 (standing assumptions of Definitions 6.4 and 7.6) → u ≥ 4, n ≥ 8, k = ⌊n/8⌋, q = q₀^{∏ n'_i} with q₀ ≥ n a prime power and n'_i ≥ n, λ_run ∈ [0, λ̄_run]; reason: Definition 7.6 uses D(q, u, n, k, λ_run) of Definition 6.4, which is defined for the parameters of Theorem 6.1
--   - generalization: C(q, u, n, k, K) the codes of Theorem 6.1 (Definition 6.9 applied to the family of Lemma 6.7) → C₀|_K (restrictCode C₀ K) for any family 𝒞 suitable for fault tolerance with parameters (q, u, n, ⌊n/8⌋, d_i = (n/8)^i) and any C₀ ∈ C^{[u]}; reason: the family of Lemma 6.7 is suitable, so this specializes to the source; mission V states Section 6.3 the same way, and Lean cannot name the construction inside a proof
--   - reading: µ(u, n, d_1) and λ̄_run, η_min, λ_min of Theorem 6.1 with the absolute exponent η of Proposition 3.3 → every η > 0 with HasFillingBound η, quantified first; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III-V)
--   - reading: a Pauli E'_in ⊔ [ℓ]-deviation σ of Enc^{⊔b̄} ⊗ I_ℓ(ρ) (after the reduction of the proof) → σ = (P ⊗ I_ℓ)(Enc^{⊔b̄} ⊗ I_ℓ(ρ)) for a Pauli superoperator P on the code qudits with ⊔_b E_{in,b}-avoiding support; reason: the proof writes σ' with σ'_{x,x'} = ρ'_{x,x'} (p. 93), i.e. no error on the external system; mission I's encoding of E ⊔ [ℓ] would also allow Paulis on [ℓ], for which the claimed form (· ⊗ I_ℓ)(ρ) cannot hold
--   - encoding: ζ = ζ_1 ⊗ ⋯ ⊗ ζ_b̄ (the restricted postselection, after decomposing it into product postselections) → ζ(y) = ∏_b ζ_b(y|_b) for given ζ_b ∈ C^{F_q^{N₀}}; reason: literal
--   - encoding: ζ̄, L̄ 'as in Claim 7.10' → hypotheses ζ̄, L̄ (Pauli, supported off B_in) satisfying the identity of Claim 7.10; reason: the claim is stated for the objects Claim 7.10 provides
--   - encoding: ζ̄ also denotes ϕ^{⊔b̄}(ζ̄) ∈ C^{F_{q'}^{b̄}} → w ↦ ζ̄((ϕ^{⊔b̄})^{-1}(w)); reason: the abuse of notation of p. 95 made explicit
--   - encoding: ∝ → ∃ c : ℂ, LHS = c • RHS; reason: as in mission III (the factor 0 is allowed)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 7.11, p. 95

import Mathlib
import Definitions.hex_b7.hex_3e.Def_AdvFTQC_AlphabetReduction_SmoothMending

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Claim 7.11** (in the proof of Lemma 7.9, Item 2; arXiv:2608.16857v2, p. 95).
Setting of the proof of Lemma 7.9, Item 2 (pp. 92-94), with the hypotheses of Lemma 7.9 and
Definition 7.6: `D = (C(q, u, n, k, K), Enc, ·)` with `C(q, u, n, k, K) = C₀|_K`, `|K| = κ`,
`G = CF_{Z,f}` on `b̄` qudits, `B_in ⊆ [b̄]`, `x_min` satisfying (54)-(55). After the reduction of the
proof, `σ = P ∘ Enc^{⊔b̄} ⊗ I_ℓ(ρ)` is a Pauli `E'_in ⊔ [ℓ]`-deviation, with `P` a Pauli superoperator on
the code qudits `N₀^{⊔b̄}` (identity on the external system, as in the proof's `σ'_{x,x'} = ρ'_{x,x'}`)
whose support is `⊔_b E_{in,b}`-avoiding (`E_{in,b} = 2^{[n]^u}|_{≥λ_max}` for `b ∈ B_in`, `∅`
otherwise), and the postselection of the `CF_{Z,F}` gate is a product `ζ = ζ_1 ⊗ ⋯ ⊗ ζ_{b̄}`.
Let `f : F_{q'}^{b̄} → F_{q'}^{b̄}`, `Enc₀ : F_q^K → C_Z` linear with `Enc₀(x) ∈ Enc(x)`, `F` the
function (56), and `ζ̄`, `L̄` as in Claim 7.10 (they satisfy its conclusion). Writing `ζ̄` also for
`ϕ^{⊔b̄}(ζ̄) ∈ C^{F_{q'}^{b̄}}` and `Enc₀` for the isometry `|x⟩⟨x'| ↦ |Enc₀(x)⟩⟨Enc₀(x')|`,
`CF^ζ_{Z,F} ⊗ I_ℓ(σ) ∝ ((Enc₀)^{⊔b̄} ∘ Ō[ζ̄] ∘ L̄) ⊗ I_ℓ(ρ)` with
`Ō[ζ̄] = (ϕ^{-1}_{q,q'})^{⊔b̄} ∘ CF^{ζ̄}_{Z,f} ∘ ϕ^{⊔b̄}_{q,q'}`. -/
theorem claim_7_11 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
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
    (ζb : ((Σ _ : Fin b, ↥K) → F) → ℂ) (Lb : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, ↥K) (Σ _ : Fin b, ↥K))
    (hLb : AdvFTQC.Gadgets.IsPauliSup Lb) (hLbsupp : AdvFTQC.Gadgets.supSupp Lb ⊆ Finset.univ.filter (fun p => p.1 ∉ Bin))
    (h710 : ∃ c : ℂ, AdvFTQC.Gadgets.tensorId (cfZMap (xminPow b xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
      c • AdvFTQC.Gadgets.tensorId (cfZMap id ζb ∘ₗ Lb) (Fin ℓ) ρ) :
    ∃ c : ℂ, AdvFTQC.Gadgets.tensorId (AdvFTQC.ErrorCorrection.cfZOn (cfMap b Enc0 φ f xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
      c • AdvFTQC.Gadgets.tensorId (basisMapSup (enc0Pow b Enc0) ∘ₗ
        cfLogical φ b f (fun w => ζb ((phiLabels (Fin b) φ).symm w)) ∘ₗ Lb) (Fin ℓ) ρ := by sorry

end AdvFTQC.AlphabetReduction
