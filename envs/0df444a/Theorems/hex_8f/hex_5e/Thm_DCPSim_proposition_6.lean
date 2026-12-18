-- Prove2me | Theorems.hex_8f.hex_5e.Thm_DCPSim_proposition_6
-- name    : DCPSim.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:41.725346+00:00
-- url     : https://prove2.me/theorems/8f5ecf92-8d89-5b6c-9c69-4589614a33e4
-- title:
--   Proposition 6 — the canonical representation determines $G$ and is determined by $G$
-- statement:
--   Every DCP subgroup $G\le D_n$ has a canonical representation (Definition 12), and if $R,R'$ are canonical representations of $G,G'\le D_n$ then $R=R'$ if and only if $G=G'$. In particular two DCP subgroups have the same canonical representation iff they are equal.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - reading: 'the canonical representation' of G → existence of a canonical representation stated as a clause; 'same representation' as R = R′ for any canonical representations R of G and R′ of G′; reason: Definition 12 presupposes that each G has one (unique RREF basis, unique Howell form [72], Lemma D.1); the clause G = G′ → R = R′ is the uniqueness
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 6, p. 10

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Definitions.hex_99.hex_7d.Def_DCPSim_Howell

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 6, p. 10 (uniqueness of the canonical representation).
Every DCP subgroup `G ≤ D_n` has a canonical representation (Definition 12), and two DCP
subgroups `G, G′ ≤ D_n` have the same canonical representation iff `G = G′`. -/
theorem proposition_6 {n : ℕ} :
    (∀ G : Subgroup (Mat n)ˣ, G ≤ DCPGroup n → ∃ R : CanonRep n, IsCanonRep G R) ∧
    ∀ (G G' : Subgroup (Mat n)ˣ), G ≤ DCPGroup n → G' ≤ DCPGroup n →
      ∀ R R' : CanonRep n, IsCanonRep G R → IsCanonRep G' R' → (R = R' ↔ G = G') := by sorry

end DCPSim
