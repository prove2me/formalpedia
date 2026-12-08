-- Prove2me | Theorems.hex_5a.hex_b6.Thm_CoupledLayerCodes_fermionic_toric_code
-- name    : CoupledLayerCodes.fermionic_toric_code
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:30.575072+00:00
-- url     : https://prove2.me/theorems/5ab64f8d-569c-5ef0-b1d4-f6a4f69f7676
-- title:
--   $\mathrm{TC}\boxtimes_{e-m}$(rotated slanted TC) via coupled layers is the 3D fermionic toric code
-- statement:
--   Take $\mathrm{CSS}_1$ the 2D toric code on the square lattice with coordinates $(x,y)$ (qubits on edges, X-stabilizers $a_v$ on vertices, Z-stabilizers $b_p$ on plaquettes) and $\mathrm{CSS}_2$ the rotated, slanted toric code with qubits on the vertices $(w,z)\in\mathbb Z^2$ and stabilizers $s_{(w,z)}$ acting on $(w-1,z),(w,z),(w,z+1),(w+1,z+1)$ by $Z$ for $w$ even and by $X$ for $w$ odd (as drawn on p. 19). Let the generator of $\mathbb Z$ act by the drawn translations ($(x,y)\mapsto(x,y)+(\tfrac12,-\tfrac12)$ on $\mathrm{CSS}_1$, $(w,z)\mapsto(w+1,z)$ on $\mathrm{CSS}_2$) with $U_{\mathrm{even}}=\mathrm{id}$, $U_{\mathrm{odd}}=h$ — the e − m duality of both toric codes — and choose the representatives $(0,z)$ for the qubits and $s_{(0,z)}$ for the stabilizers of $\mathrm{CSS}_2/\mathbb Z$. Then the data are valid, the coupled-layer construction of $\mathrm{TC}\boxtimes_{e-m}\mathrm{CSS}_2$ lives on the edges of the cubic lattice (layer qubits $e\otimes(0,z)$ on the edges of layer $z$, X-ancillas $v\otimes s_{(0,z)}$ on the z-edges), its code-switching terms $\beta(e,s_{(0,z)})$ (on x−z and y−z plaquettes) and its remaining terms $\xi(a_v,z)$, $\zeta(b_p,z)$ are exactly the terms drawn on p. 19, and together they form the stabilizer group of the 3D fermionic toric code.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: CSS codes A → Q → B with their X- and Z-stabilizers, tensor products, duals and doubles of chain complexes → CellCx C: one type of cells with degree −1 (X-stabilizer), 0 (qubit), +1 (Z-stabilizer), coboundary cob and boundary bd; tensor product on C₁ × C₂ (degree ±2 cells are not part of the code); reason: a based three-term complex is the same data; one cell type lets an e − m action exchange X- and Z-stabilizers
--   - reading: CSS₂, the translations and all output terms are only drawn (p. 19) → transcribed from the page image at 200 dpi in doubled coordinates: s_{(w,z)} on (w−1,z),(w,z),(w,z+1),(w+1,z+1); CSS₁ generator = translation by (1, −1); β(e, s_{(0,z)}) = Z on e in layers z, z+1, X on e − (1,−1) in layer z and e + (1,−1) in layer z+1, Z on the z-edges at the endpoints of e; ξ(a_v, z) = X on the 4 edges at v and the z-edges above and below; ζ(b_p, z) = Z on the 4 edges of p, X on the z-edge above the corner p + (1,−1) and below the corner p − (1,−1); reason: the pictures are the paper's definitions; each transcribed term was re-derived from Sec. VI A with these inputs
--   - reading: "they form the stabilizer group of 3D fermionic TC [32]" → the target fermionicTC is the span of the drawn terms β, ξ, ζ over all edges, vertices, plaquettes and layers; reason: the paper identifies the 3D fermionic toric code with the group these terms generate
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, 3D fermionic toric code from e − m balancing (Sec. VI B 1), p. 19

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

namespace CoupledLayerCodes

/-- **3D fermionic toric code from e − m balancing** (arXiv:2608.10069v1, Sec. VI B 1, p. 19).
Take `CSS₁` the 2D toric code (qubits on edges, `a_v` on vertices, `b_p` on plaquettes) and `CSS₂`
the rotated slanted toric code `⟨s_{(w,z)}⟩` on the vertices `(w, z)` of the square lattice (Z-type for
`w` even, X-type for `w` odd, as drawn); let `ℤ` act by the drawn translations with `U_even = id`,
`U_odd = h` (the e − m duality of both toric codes), with representatives the qubits `(0, z)` and the
stabilizers `s_{(0,z)}`. Then all data are valid, the coupled-layer construction of
`TC ⊠_{e−m} CSS₂` lives on the edges of the cubic lattice, its code-switching terms
`β(e, s_{(0,z)})` and kept terms `ξ(a_v, z)`, `ζ(b_p, z)` are exactly the terms drawn on p. 19, and
together they generate the stabilizer group of the 3D fermionic toric code. -/
theorem fermionic_toric_code :
    toricCode.IsValid ∧ slantTC.IsValid ∧ IsEmSymR toricCode tcAct zpar ∧
    IsEmSymL slantTC slantAct zpar ∧ IsLeftSection slantAct slantRep slantElt ∧
    (∀ e z, toricCode.deg e = 0 →
      relabel fermEdgeMap
          (emBeta toricCode slantTC tcAct zpar slantRep slantElt e (Sum.inr (0, z))) =
        fermBeta e z) ∧
    (∀ v z, toricCode.deg v = -1 →
      relabel fermEdgeMap
          (emXi toricCode slantTC tcAct zpar slantRep slantElt v (Sum.inl (0, z))) =
        fermXi v z) ∧
    (∀ p z, toricCode.deg p = 1 →
      relabel fermEdgeMap
          (emZeta toricCode slantTC tcAct zpar slantRep slantElt p (Sum.inl (0, z))) =
        fermZeta p z) ∧
    Submodule.map (relabelL fermEdgeMap)
        (Submodule.span (ZMod 2)
          (emSwitchSet toricCode slantTC tcAct zpar slantRep slantElt ∪
            emKeptSet toricCode slantTC tcAct zpar slantRep slantElt)) =
      fermionicTC := by sorry

end CoupledLayerCodes
