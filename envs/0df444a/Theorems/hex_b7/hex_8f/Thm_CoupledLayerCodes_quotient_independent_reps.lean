-- Prove2me | Theorems.hex_b7.hex_8f.Thm_CoupledLayerCodes_quotient_independent_reps
-- name    : CoupledLayerCodes.quotient_independent_reps
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:34.711219+00:00
-- url     : https://prove2.me/theorems/b78fc14c-a58c-532a-9b73-7e5397fe2a07
-- title:
--   The quotient does not depend on the representatives, up to onsite $U_g$
-- statement:
--   Under a right $G$-symmetry as in Sec. V (free action, $U_gU_{g'}=U_{gg'}$):
--   1. choosing a different qubit representative $\tilde q'\sim\tilde q$, related by $\tilde q=\tilde q'\cdot g$, gives $T^{\tilde s}_{\tilde q'}=U_gT^{\tilde s}_{\tilde q}U_g^\dagger$: a single unitary $U_g$ on this qubit;
--   2. choosing a different representative for the stabilizers, $\tilde s=\tilde s'\cdot g$ (i.e. $\tilde s=\mathcal U_g(\tilde s')$), leaves $T^{\tilde s'}_{\tilde q}=T^{\tilde s}_{\tilde q}$ unchanged.
--   Hence the quotient $S/G$ is independent of the choice of representatives (up to onsite $U_g$).
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - generalization: stabilizer representatives s̃ ∼ s̃′ of the code → clause 2 holds for any operators P, P′ with P = 𝒰_g(P′); reason: the computation on p. 17 uses no property of stabilizers; stabilizers are a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Independence of representatives (Sec. V), p. 17

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient

namespace CoupledLayerCodes

/-- **Independence of representatives** (arXiv:2608.10069v1, Sec. V, p. 17).
Under a right `G`-symmetry as in Sec. V:
1. choosing a different qubit representative `q̃' ∼ q̃` with `q̃ = q̃' · g` gives
   `T^{s̃}_{q̃'} = U_g T^{s̃}_{q̃} U_g†` (a single unitary `U_g` on that qubit), for every operator `s̃`;
2. choosing a different stabilizer representative, `s̃ = s̃' · g` (i.e. `s̃ = 𝒰_g(s̃')`), leaves
   `T^{s̃'}_{q̃} = T^{s̃}_{q̃}` unchanged.
Hence the quotient `S/G` does not depend on the representatives (up to onsite `U_g`). -/
theorem quotient_independent_reps {G Q : Type*} [Group G] (act : Q → G → Q) (c : G → Cliff1)
    (rep : Q → Q) (elt : Q → G) (hact : IsRightAction act) (hfree : IsFreeRight act)
    (hc : IsCliffRep c) (hsec : IsRightSection act rep elt) :
    (∀ (rep' : Q → Q) (elt' : Q → G), IsRightSection act rep' elt' →
      ∀ (P : Pauli Q) (r r' : Q) (g : G), r = act r' g → rep r = r → rep' r' = r' →
        quotT c rep' elt' P r' = (c g).symm (quotT c rep elt P r)) ∧
    (∀ (P P' : Pauli Q) (g : G), P = actR act c g P' →
      ∀ r, quotT c rep elt P' r = quotT c rep elt P r) := by sorry

end CoupledLayerCodes
