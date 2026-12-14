-- Prove2me | Theorems.hex_99.hex_f4.Thm_CoupledLayerCodes_cone_gamma_correspondence
-- name    : CoupledLayerCodes.cone_gamma_correspondence
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:12.929355+00:00
-- url     : https://prove2.me/theorems/99f4e7cf-fa1c-5e73-8779-07d3860d5e35
-- title:
--   Mapping cones on X-excitations correspond bijectively to algebra-preserving maps $\Gamma_x$
-- statement:
--   Fix a valid CSS code $A\xrightarrow{\delta}Q\xrightarrow{d^T}B$ and X-excitations $\epsilon_x:E_x\to Q$.
--   1. Mapping cones as in Fig. 5, i.e. pairs of linear maps $\epsilon'_x:E_x\to Q_x$, $d':B\to Q_x$ with $d^T\epsilon_x=d'^T\epsilon'_x$, are in bijection with algebra-preserving maps $\Gamma_x$ on the excitation algebra $\mathcal A_x=\langle\epsilon_x(e_x),d(b),\delta(a)\rangle$ with image on $Q_x$ that send every $\epsilon_x(e_x)$ to an X-type operator, every $d(b)$ to a Z-type operator, every $\delta(a)$ to $1$, and preserve all commutation relations; a cone corresponds to $\epsilon_x(e_x)\mapsto\epsilon'_x(e_x)$, $d(b)\mapsto d'(b)$, $\delta(a)\mapsto1$.
--   2. Without the condition $\Gamma_x(a)=1$: diagrams $(\epsilon'_x,d',\delta')$ in which both squares commute, $d^T\epsilon_x=d'^T\epsilon'_x$ and $d^T\delta=d'^T\delta'$, are in bijection with the commutation-preserving maps sending $\epsilon_x(e)$, $\delta(a)$ to X-type and $d(b)$ to Z-type operators, via $\delta(a)\mapsto\delta'(a)$.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: CSS codes over arbitrary bases, products such as ∏_{b₂∋q₂} over the stabilizers containing a qubit → CSSCode records δᵀ(q), dᵀ(q) as finite sets (IsValid: they are the transposes), i.e. every qubit lies in finitely many stabilizers; reason: the products in ξ, ζ (p. 8) are only Pauli operators when finite; every finite code is included, and no finiteness of the bases is assumed
--   - reading: "Γx(εx(ex)) are Pauli-X operators", "the Pauli-Z operators Γx(d(b))"; "a bijection between the mapping cones ... and pairs of Γx and Ex with Γx(a) = 1" → the class of Γ_x requires X-type images of ε_x(e), Z-type images of d(b) (and X-type images of δ(a) in part 2); the bijection is an explicit Equiv for fixed ε_x sending a cone to its operator map; reason: the paper uses these types to read off ε′_x and d′; Γ_x is specified on generators only (p. 6)
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Mapping cone and algebra-preserving map correspondence (Sec. II C), p. 6

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

namespace CoupledLayerCodes

/-- **Mapping cones and algebra-preserving maps** (arXiv:2608.10069v1, Sec. II C, p. 6).
Fix a valid CSS code `A → Q → B` and X-excitations `ε_x : E_x → Q`.
1. Mapping cones as in Fig. 5 — pairs `(ε'_x, d')` with `dᵀ ε_x = d'ᵀ ε'_x` — are in bijection with
   algebra-preserving maps `Γ_x` on `𝒜_x = ⟨ε_x(e), d(b), δ(a)⟩` sending each `ε_x(e)` to an X-type
   and each `d(b)` to a Z-type operator on `Q_x`, every `δ(a)` to `1`, and preserving commutation
   relations; the bijection sends a cone to `ε_x(e) ↦ ε'_x(e), d(b) ↦ d'(b), δ(a) ↦ 1`.
2. Without the condition `Γ_x(a) = 1`: diagrams `(ε'_x, d', δ')` with both squares commuting
   (`dᵀ ε_x = d'ᵀ ε'_x`, `dᵀ δ = d'ᵀ δ'`) are in bijection with the commutation-preserving maps
   sending `δ(a)` to X-type operators, via `δ(a) ↦ δ'(a)`. -/
theorem cone_gamma_correspondence {A Q B E Qx : Type*} (C : CSSCode A Q B) (hC : C.IsValid)
    (ε : E → Q →₀ ZMod 2) :
    (∃ Φ : {p : (E → Qx →₀ ZMod 2) × (B → Qx →₀ ZMod 2) //
          ∀ e b, dot (ε e) (C.d b) = dot (p.1 e) (p.2 b)} ≃
        {Γ : E ⊕ B ⊕ A → Pauli Qx // IsXGamma C ε Γ},
      ∀ p, (Φ p).1 = coneGamma (A := A) p.1.1 p.1.2) ∧
    (∃ Ψ : {p : (E → Qx →₀ ZMod 2) × (B → Qx →₀ ZMod 2) × (A → Qx →₀ ZMod 2) //
          (∀ e b, dot (ε e) (C.d b) = dot (p.1 e) (p.2.1 b)) ∧
            ∀ a b, dot (C.δ a) (C.d b) = dot (p.2.2 a) (p.2.1 b)} ≃
        {Γ : E ⊕ B ⊕ A → Pauli Qx // IsXGammaGen C ε Γ},
      ∀ p, (Ψ p).1 = coneGammaGen p.1.1 p.1.2.1 p.1.2.2) := by sorry

end CoupledLayerCodes
