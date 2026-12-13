-- Prove2me | Theorems.hex_5e.hex_58.Thm_LPCA_coordinatePrimeStructureTheorem
-- name    : LPCA.coordinatePrimeStructureTheorem
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-13T15:57:52.976586+00:00
-- url     : https://prove2.me/theorems/5e58cead-73df-5656-b98e-09fc6c1979c3
-- title:
--   Theorem 6.2 — coordinate-prime structure theorem
-- statement:
--   Let $\Delta$ be a simplicial complex on a finite vertex set $V$, let $\Bbbk$ be a field, and let $\Bbbk[\Delta]=S/I_\Delta$ be its Stanley–Reisner ring, where $S=\Bbbk[x_v:v\in V]$. Fix a subset $U\subseteq V$ (arbitrary, not necessarily a face) and put
--   $$T=V\setminus U,\qquad \mathfrak p_U=(x_t:t\in T)\subseteq S,\qquad S_T=\Bbbk[x_t:t\in T],\qquad \mathfrak m_T=(x_t:t\in T)\subseteq S_T .$$
--   For $A\subseteq U$ let $\Gamma_A(\Delta)=\{\tau\subseteq T: A\cup\tau\in\Delta\}$, a simplicial complex on $T$ (void when $A\notin\Delta$), and let $M_A$ be the $\Bbbk$-span of the monomials $x^c$, $c\in\mathbb N^U$, with positive support $\operatorname{supp}_+(c)=\{u: c_u>0\}$ equal to $A$. Multidegrees in $\mathbb Z^V$ are written $(c;b)$ with $c\in\mathbb Z^U$, $b\in\mathbb Z^T$.
--
--   **Theorem (coordinate-prime structure theorem).** For every $q\ge 0$ there is an isomorphism
--   $$\Phi:\ H^q_{\mathfrak p_U}(\Bbbk[\Delta])\ \xrightarrow{\ \cong\ }\ \bigoplus_{A\subseteq U} H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_A(\Delta)]\bigr)\otimes_\Bbbk M_A$$
--   with the following properties.
--
--   1. $\Phi$ is $S_T$-linear, with $S_T$ acting on the target through the local cohomology factors.
--   2. If $a\in\mathbb Z^V$ has a negative $U$-coordinate, then $H^q_{\mathfrak p_U}(\Bbbk[\Delta])_a=0$.
--   3. For $c\in\mathbb N^U$ and $b\in\mathbb Z^T$, $\Phi$ maps the degree-$(c;b)$ piece onto $H^q_{\mathfrak m_T}(\Bbbk[\Gamma_{A}(\Delta)])_b\otimes x^c$ inside the $A$-summand, $A=\operatorname{supp}_+(c)$; in particular
--   $$H^q_{\mathfrak p_U}(\Bbbk[\Delta])_{(c;b)}\cong H^q_{\mathfrak m_T}\bigl(\Bbbk[\Gamma_{\operatorname{supp}_+(c)}(\Delta)]\bigr)_b .$$
--   4. For $u\in U$, $A\subseteq U$, $h\in H^q_{\mathfrak m_T}(\Bbbk[\Gamma_A(\Delta)])$ and $m\in M_A$:
--      * (i) if $u\in A$, then $\Phi\bigl(x_u\cdot\Phi^{-1}(h\otimes m)\bigr)=h\otimes x_u m$ in the $A$-summand (exponent shift);
--      * (ii) if $u\notin A$, then $\Phi\bigl(x_u\cdot\Phi^{-1}(h\otimes m)\bigr)=\rho_{A,A\cup\{u\}}(h)\otimes x_u m$ in the $(A\cup\{u\})$-summand, where $\rho_{A,B}$ is the map on $H^q_{\mathfrak m_T}$ induced by the surjection $\Bbbk[\Gamma_A(\Delta)]\twoheadrightarrow\Bbbk[\Gamma_B(\Delta)]$ for $A\subseteq B$.
--   5. The Boolean squares commute: for $A\subseteq U$ and $u,v$,
--   $$\rho_{A\cup\{u\},A\cup\{u,v\}}\circ\rho_{A,A\cup\{u\}}=\rho_{A\cup\{v\},A\cup\{u,v\}}\circ\rho_{A,A\cup\{v\}} .$$
--
--   Since the variables $x_t$ ($t\in T$) and $x_u$ ($u\in U$) generate $S$, properties 1 and 4 determine the transported $S$-module structure on the target, so $\Phi$ is an isomorphism of $S=S_T[x_u:u\in U]$-modules for the action described in (i)–(ii); property 3 says it respects the $\mathbb Z^V$-grading. For $U=\{i\}$ the two summands are $A=\varnothing$ and $A=\{i\}$, with $\Gamma_\varnothing(\Delta)=\operatorname{del}_\Delta(i)$ and $\Gamma_{\{i\}}(\Delta)=\operatorname{link}_\Delta(i)$, and the theorem specializes to the vertex-prime structure theorem with its attachment map.
--
--   **Formalization note.** $H^q_{\mathfrak p_U}(\Bbbk[\Delta])$ is the platform's local cohomology `supportCohomology` with support in the variables of $T$ (`coordinateCechSupport U`), regarded as a $\Bbbk$-vector space; $H^q_{\mathfrak m_T}(\Bbbk[\Gamma_A(\Delta)])$ is the same construction for the complex $\Gamma_A(\Delta)$ on the vertex type $T$, with support in all of $T$. Graded pieces are the published `supportCohomologyPiece`s (ranges of the homogeneous Čech inclusions), and the embedding `rank : V ↪ ℕ` fixes the vertex order used for Čech signs. The $S_T$-action on $H^q_{\mathfrak p_U}$ is through the renaming $S_T\to S$. Item 3 is stated both as the image equality and, separately, as the existence of a $\Bbbk$-linear isomorphism of the pieces. The Boolean square is stated for arbitrary $u,v\in V$, which includes the case of distinct $u,v\in U\setminus A$ in the source.
-- source:
--   https://arxiv.org/abs/2609.02858v1 (Localized Persistent Commutative Algebra), Section 6 "Coordinate primes and Boolean multiplication diagrams", §6.1 "The coordinate-prime structure theorem", Theorem 6.2: the isomorphism of Z^n-graded S_T-modules H^q_{p_U}(k[Δ]) ≅ ⊕_{A⊆U} H^q_{m_T}(k[Γ_A(Δ)]) ⊗_k M_A; the multidegree formula (piece (c;b) ≅ H^q_{m_T}(k[Γ_A(Δ)])_b if c ∈ N^U and A = supp_+(c), 0 if c ∉ N^U); the x_u-action, u ∈ U: (i) u ∈ A exponent shift in the A-summand, (ii) u ∉ A map to the A∪{u}-summand induced by k[Γ_A(Δ)] ↠ k[Γ_{A∪{u}}(Δ)]; these maps make the isomorphism one of S = S_T[x_u : u ∈ U]-modules; Boolean squares commute. Setup (T = [n] \ U, p_U, S_T, m_T, Γ_A(Δ), M_A) from the beginning of Section 6.

import Definitions.hex_5b.hex_33.Def_LPCA_CoordinatePrimeStructure_Target_Defs
import Definitions.hex_20.hex_75.Def_LPCA_Solutions_LPCA_CoordinateBooleanDiagram_SixTwo20261211_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory TensorProduct

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.coordinatePrimeStructureTheorem (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (q : ℕ) :
    ∃ Φ : supportCohomologyField k K (coordinateCechSupport U) q ≃ₗ[k]
        coordinateTensorTargetModule k K U q,
      (∀ (s : MvPolynomial {v : V // v ∉ U} k)
          (x : supportCohomologyField k K (coordinateCechSupport U) q),
        Φ (MvPolynomial.rename (coordinateComplementEmbedding U) s • x) = s • Φ x) ∧
      (∀ a : V → ℤ, (∃ v ∈ U, a v < 0) →
        supportCohomologyPiece k rank K (coordinateCechSupport U) a q = ⊥) ∧
      (∀ (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ),
        (supportCohomologyPiece k rank K (coordinateCechSupport U)
            (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q).map Φ.toLinearMap =
          coordinateTensorTargetPiece k rank K U q c b) ∧
      (∀ (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ),
        Nonempty (supportCohomologyPiece k rank K (coordinateCechSupport U)
            (extendCoordinateDegree U (fun v => (c v : ℤ)) b) q ≃ₗ[k]
          supportCohomologyPiece k ((coordinateComplementEmbedding U).trans rank)
            (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ b q)) ∧
      (∀ (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U) (hu : u.1 ∈ A)
          (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A),
        Φ ((MvPolynomial.X u.1 : MvPolynomial V k) •
            Φ.symm (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩
              (h ⊗ₜ[k] m))) =
          DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩
            (h ⊗ₜ[k] coordinateMonomialMul k U A A u (Finset.insert_eq_of_mem hu) m)) ∧
      (∀ (u : {v : V // v ∈ U}) (A : Finset V) (hA : A ∈ Set.Iic U) (_hu : u.1 ∉ A)
          (h : coordinateGammaSupportField k K U A q) (m : coordinateMonomialSpace k U A),
        Φ ((MvPolynomial.X u.1 : MvPolynomial V k) •
            Φ.symm (DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q) ⟨A, hA⟩
              (h ⊗ₜ[k] m))) =
          DirectSum.lof k (Set.Iic U) (coordinateTensorSummand k K U q)
            ⟨insert u.1 A, Set.mem_Iic.mpr (Finset.insert_subset u.2 (Set.mem_Iic.mp hA))⟩
            (coordinateAttachmentMap k K U A (insert u.1 A) (Finset.subset_insert u.1 A) q h ⊗ₜ[k]
              coordinateMonomialMul k U A (insert u.1 A) u rfl m)) ∧
      (∀ (A : Finset V) (u v : V),
        coordinateAttachmentMap k K U A (insert u A) (Finset.subset_insert u A) q ≫
            coordinateAttachmentMap k K U (insert u A) (insert u (insert v A))
              (Finset.insert_subset_insert u (Finset.subset_insert v A)) q =
          coordinateAttachmentMap k K U A (insert v A) (Finset.subset_insert v A) q ≫
            coordinateAttachmentMap k K U (insert v A) (insert u (insert v A))
              (Finset.subset_insert u (insert v A)) q) := by sorry
