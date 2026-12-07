-- Prove2me | Theorems.hex_6a.hex_03.Thm_QFTLocalOps_lemma_66
-- name    : QFTLocalOps.lemma_66
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:48.427619+00:00
-- url     : https://prove2.me/theorems/6a0328e0-b5c9-51dd-9830-f007692768e5
-- title:
--   Lemma 66 — factorization along the Appendix K protocol
-- statement:
--   Let a network of FV schemes (nodes $1,\dots,n$, zones in the compact $O$) act on target, probes and ancillas; $R^X_\pm,U^X$ a spacelike Bell setup around $O$, $R^{X,j}_\pm$ as in (K3), $A_j,B_j$ as in (K4)-(K5). For $O_A\in A(R^A_+)$, $O_B\in A(R^B_+)$ let $O_n=O_AO_B$ and $O_{j-1}=\sum_{c_j}\hat\Omega^{j,c(\wedge j)}_{c_j}(O_j)$ (K8). Then $O_j=O^{A,c(A_j)}_jO^{B,c(B_j)}_j$ (K9), the factors localized in $R^{A,j}_+,R^{B,j}_+$, acting trivially on the probes and ancillas not involved in the nodes $k>j$, and $O^{A,c(A_j)}_j=\theta^{A,c(A_j)}_j(O_A)$, $O^{B,c(B_j)}_j=\theta^{B,c(B_j)}_j(O_B)$ (K10) for unital completely positive maps $\theta$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - reading: FV schemes (Section II F prose; probes of the same type, Section V) and networks of FV schemes with feed-forward (Section V C 1, Appendix K (K1)-(K7)) → `FVScheme` / `FVNetwork`: free scalar probes and ancillas represented on ℓ²(ℕ); composite space characterised by product vectors; coupled theory a net of von Neumann algebras on the composite space equal to the uncoupled net in K⁺ and to Θ⁻¹ of it in K⁻; scattering morphism Θ = V^*•V unitarily implemented and acting trivially on U(L) for L ⊂ K^⊥ (p. 9); probe states normal; measurement nodes Lüders instruments of POVMs localized in the node zone, of fields on which every later node acts trivially (Appendix K: each probe is measured once, after its coupling); reason: the paper prescribes these objects in prose; the GNS representations used are separable and infinite dimensional and the free-field couplings are implemented by unitaries
--   - reading: completely positive and trace-preserving maps θ acting on observables → unital completely positive maps B(H) → B(H ⊗ ℓ²) (Heisenberg picture); reason: θ acts on observables; trace preservation in the Schrödinger picture is unitality in the Heisenberg picture
--   - reading: probe systems not associated to the instruments localized in {O_k : k > j} → environment fields on which every node k > j acts trivially (commutes with right multiplication by their operators); reason: the model has no other record of the association
--   - reading: θ^{A,c(A_j)}_j → maps independent of O_A, O_B and depending on c only through c(A_j), resp. c(B_j); reason: the superscripts in the paper
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 62, Lemma 66

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_44.hex_e0.Def_QFTLocalOps_Causal
import Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell
import Definitions.hex_d2.hex_43.Def_QFTLocalOps_Box
import Definitions.hex_9c.hex_57.Def_QFTLocalOps_FV

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 66, p. 62 (Appendix K). Let a network of FV schemes (nodes
`1, …, n` with zones `O_j` inside the compact `O`) act on target, probes and ancillas; let
`R^X_±, U^X` be a spacelike Bell setup around `O` and `R^{X,j}_±` regions as in (K3), with index sets
`A_j, B_j` of (K4)-(K5) (`X_n = ∅`). Let `O_A ∈ A(R^A_+)`, `O_B ∈ A(R^B_+)` (target algebra) and
define `O_n = O_A O_B` (as `O_A O_B ⊗ 1`), `O_{j-1} = Σ_{c_j} Ω̂^{j,c(∧j)}_{c_j}(O_j)` (K8). Then
`O_j = O^{A,c(A_j)}_j O^{B,c(B_j)}_j` (K9) where the factors are localized in `R^{A,j}_+`,
`R^{B,j}_+`, act trivially on every probe/ancilla field not involved in the nodes `k > j`, and
`O^{A,c(A_j)}_j = θ^{A,c(A_j)}_j(O_A)`, `O^{B,c(B_j)}_j = θ^{B,c(B_j)}_j(O_B)` (K10) for unital completely
positive maps `θ` (Heisenberg picture of completely positive trace-preserving maps) depending on `c`
only through `c(A_j)`, resp. `c(B_j)`. -/
theorem lemma_66 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] {st : Spacetime E M} (Φ : FreeScalarQFT st)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : WeylRep H Φ.σ) (Nw : Φ.FVNetwork π) (O : Set M) (hO : IsCompact O)
    (hzones : ∀ k, Nw.O k ⊆ O) (B : Spacetime.BellRegions M)
    (hB : st.IsSpacelikeBellSetup O B) (RAp RAm RBp RBm : ℕ → Set M)
    (hreg : ∀ j, 1 ≤ j → j ≤ Nw.n → st.IsRegion (RAp j) ∧ st.IsRegion (RAm j) ∧
      st.IsRegion (RBp j) ∧ st.IsRegion (RBm j))
    (hK3 : ∀ j (hj : 1 ≤ j ∧ j ≤ Nw.n),
      RAp j ⊆ st.outR (Nw.O ⟨j - 1, by omega⟩) ∧ RAm j ⊆ st.inR (Nw.O ⟨j - 1, by omega⟩) ∧
      RBp j ⊆ st.outR (Nw.O ⟨j - 1, by omega⟩) ∧ RBm j ⊆ st.inR (Nw.O ⟨j - 1, by omega⟩) ∧
      RAp j ⊆ st.Dp (RAm j) ∧ RBp j ⊆ st.Dp (RBm j))
    (hchain : ∀ j, 2 ≤ j → j ≤ Nw.n → RAm j = RAp (j - 1) ∧ RBm j = RBp (j - 1))
    (hends : RAp Nw.n = B.RAp ∧ RBp Nw.n = B.RBp ∧ RAm 1 = B.RAm ∧ RBm 1 = B.RBm) :
    let Oz : ℕ → Set M := fun j => if h : 1 ≤ j ∧ j ≤ Nw.n then Nw.O ⟨j - 1, by omega⟩ else ∅
    ∀ j, 1 ≤ j → j ≤ Nw.n →
      ∃ θA θB : ((l : Fin Nw.n) → Fin (Nw.A l)) →
          CompletelyPositiveMap (H →L[ℂ] H) (L2 →L[ℂ] L2),
        (∀ c, θA c 1 = 1 ∧ θB c 1 = 1) ∧
        (∀ c c', (∀ l : Fin Nw.n, l.val + 1 ∈ st.idxSet Oz RAp Nw.n j → c l = c' l) →
          θA c = θA c') ∧
        (∀ c c', (∀ l : Fin Nw.n, l.val + 1 ∈ st.idxSet Oz RBp Nw.n j → c l = c' l) →
          θB c = θB c') ∧
        ∀ OA ∈ Φ.locVN π B.RAp, ∀ OB ∈ Φ.locVN π B.RBp, ∀ Y : L2 →L[ℂ] L2,
          Nw.T.IsTensorOp Y (OA * OB) 1 → ∀ c,
            Nw.backward Y (Nw.n - j) c = θA c OA * θB c OB ∧
            θA c OA ∈ Nw.compositeVN (RAp j) ∧ θB c OB ∈ Nw.compositeVN (RBp j) ∧
            ∀ i, (∀ k : Fin Nw.n, j ≤ k.val → Nw.NodeTrivialOn k i) →
              ∀ Z ∈ Nw.envOps i, θA c OA * Z = Z * θA c OA ∧ θB c OB * Z = Z * θB c OB := by sorry

end QFTLocalOps
