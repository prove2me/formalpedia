-- Prove2me | Theorems.hex_81.hex_9d.Thm_CoupledLayerCodes_xcube_coupled_layer
-- name    : CoupledLayerCodes.xcube_coupled_layer
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:33.109298+00:00
-- url     : https://prove2.me/theorems/819d0d65-9704-509c-8f73-47448d88e914
-- title:
--   The X-cube model is the CSS coupled-layer code of Eq. (3), cone (4) and the X-basis repetition code
-- statement:
--   On the periodic $L_x\times L_y\times L_z$ cubic lattice with $L_x,L_y,L_z\ge2$: take $\mathrm{CSS}_1$ the classical code of Eq. (3), $E\xrightarrow{d_1^T}V\oplus V$ (Ising chains along the x- and y-lines, $b_{v,x}=ZZ$, $b_{v,y}=ZZ$), the mapping cone (4) ($\epsilon_x=(\mathbb 1\otimes\partial^y\ \ \partial^x\otimes\mathbb 1)^T$, plaquette excitations $e_{x,p}$; $\epsilon'_x=\partial^x\otimes\partial^y$; $d'^T=(\mathbb 1\ \mathbb 1)^T$, i.e. $\Gamma_x(b_{v,x})=\Gamma_x(b_{v,y})=Z_v$ and $\Gamma_x(e_{x,p})$ = X on the four corners of $p$) and $\mathrm{CSS}_2$ the X-basis repetition code $\delta_2=\partial^z:E^z\to V^z$. Then the cone preserves the commutation relations (the data are valid), the coupled-layer qubits $(E\otimes V^z)\oplus(V\otimes E^z)$ are exactly the edges of the cubic lattice, the X-stabilizers $\alpha(p,e^z)$ are the twelve-body cube terms, the Z-stabilizers $\zeta(v_x,v^z)$, $\zeta(v_y,v^z)$ are the four-body vertex terms in the xz- and yz-planes, and together they generate the stabilizer group of the X-cube model (cube terms and the vertex terms in all three planes).
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: "the classical code defined in Eq. 3", lattice size and boundary not stated in Sec. III C → the periodic L_x × L_y × L_z lattice with every L ≥ 2; reason: Appendix A.1 counts this example with periodic boundary conditions (p. 31); excluded: a direction of length 1, where an edge is a loop and the two x-edges at a vertex coincide
--   - reading: the cube term, the vertex terms and the maps of Eqs. (3)–(4) are only drawn (pp. 6–7, 10) → transcribed from the page images: cube term X on the 12 edges of a cube; ζ(v_x, v^z) = Z on the two x-edges and the two z-edges at the vertex; ζ(v_y, v^z) likewise with y-edges; reason: the drawings are the definitions in the paper
--   - reading: "Together they generate the stabilizer group of X-cube model" → equality of the image of Eq. (5) under the edge identification with the span of all cube terms and all xy-, xz-, yz-vertex terms (the X-cube model, defined independently); reason: the xy-vertex term is the product of the other two, as the paper's two vertex terms per vertex indicate
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, X-cube model as a CSS coupled-layer code (Sec. III C), p. 10

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer
import Definitions.hex_69.hex_98.Def_CoupledLayerCodes_XCube

namespace CoupledLayerCodes

/-- **The X-cube model as a CSS coupled-layer code** (arXiv:2608.10069v1, Sec. II C 1 and
Sec. III C, pp. 6–11), on the periodic `L_x × L_y × L_z` cubic lattice with every `L ≥ 2`.
Take `CSS₁` the classical code of Eq. (3) (Ising chains along the x- and y-lines), the mapping cone
(4) (plaquette excitations, `ε'_x = ∂ˣ ⊗ ∂ʸ`, `d'ᵀ = (𝟙 𝟙)ᵀ`) and `CSS₂` the X-basis repetition
code along `z`. Then the cone preserves commutation relations (the data are valid), the coupled-layer
qubits are exactly the edges of the cubic lattice, `α(p, eᶻ)` is the twelve-body cube term,
`ζ(v_x, vᶻ)` and `ζ(v_y, vᶻ)` are the four-body vertex terms in the xz- and yz-planes, and the
CSS coupled-layer code (Eq. (5)) is the stabilizer group of the X-cube model. -/
theorem xcube_coupled_layer (Lx Ly Lz : ℕ) (hx : 2 ≤ Lx) (hy : 2 ≤ Ly) (hz : 2 ≤ Lz) :
    (XCube.cone4 Lx Ly).IsValid (XCube.isingCSS Lx Ly) ∧ (XCube.data Lx Ly Lz).IsValid ∧
    Function.Bijective (XCube.edgeMap Lx Ly Lz) ∧
    (∀ p k, relabel (XCube.edgeMap Lx Ly Lz) ((XCube.data Lx Ly Lz).α p k) =
      XCube.cubeTerm Lx Ly Lz (p.1, p.2, k)) ∧
    (∀ v k, relabel (XCube.edgeMap Lx Ly Lz) ((XCube.data Lx Ly Lz).ζ (Sum.inl v) k) =
      XCube.vertexTerm Lx Ly Lz (v.1, v.2, k) 0 2) ∧
    (∀ v k, relabel (XCube.edgeMap Lx Ly Lz) ((XCube.data Lx Ly Lz).ζ (Sum.inr v) k) =
      XCube.vertexTerm Lx Ly Lz (v.1, v.2, k) 1 2) ∧
    Submodule.map (relabelL (XCube.edgeMap Lx Ly Lz)) (XCube.data Lx Ly Lz).group =
      XCube.xcubeGroup Lx Ly Lz := by sorry

end CoupledLayerCodes
