-- Prove2me | Theorems.hex_4b.hex_e8.Thm_QReadingCap_proposition_1
-- name    : QReadingCap.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:02.107275+00:00
-- url     : https://prove2.me/theorems/4be8a458-f1c4-5576-a271-1183b01af30b
-- title:
--   Proposition 1 — every jointly covariant memory cell is jointly teleportation-simulable with resource states $\{\mathcal R^x(\Phi_{RB'})\}$
-- statement:
--   Let $G$ be a finite group with a projective unitary representation $U$ on $\mathcal H_{B'}$ ($\dim\ge1$) that is a one-design and a projective unitary representation $V$ on $\mathcal H_B$, and let $\{\mathcal R^x_{B'\to B}\}_{x\in X}$ be finite-dimensional channels, each covariant with respect to $(U,V)$. Then the cell is jointly teleportation-simulable with resource states $\omega^x=(\mathrm{id}_R\otimes\mathcal R^x)(\Phi_{RB'})$, $R\cong B'$: there is one LOCC channel $L$ for the cut $RB'|B$ with $\mathcal R^x(\rho)=L(\rho_{B'}\otimes\omega^x_{RB})$ for every state $\rho$ and every $x$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: quantum channels N^x_{B′→B} (CPTP maps) forming the memory cell → N : χ → WildeQIT.QChannel β' β (published Kraus form), cell x ↦ (N x).apply; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - reading: jointly covariant: for all x, R^x is covariant with respect to the group G (Definitions 1, 5) → every R^x covariant with respect to one pair (U, V), U a one-design; reason: the proof uses one POVM {E^g} and one set of corrections, so the representations are common to the cell (BRIEF reading)
--   - generalization: representations of G → projective unitary representations; reason: Section II-D says projective; genuine ones are the case c = 1
--   - encoding: LOCC channel L_{B′RB→B} (Section II-C), cut RB′|B → IsLOCCToBob: published WildeQIT.EntManip.IsLOCC (finite-dimensional intermediate systems) followed by discarding Alice's final system; reason: the rounds (II.22)–(II.23) as printed; the output of L is Bob's B, so Alice's remaining systems are traced out (a local operation)
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Proposition 1

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
import Definitions.hex_0f.hex_56.Def_QReadingCap_Divergences
import Definitions.hex_67.hex_58.Def_QReadingCap_Protocols
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_2b.hex_9f.Def_QReadingCap_CellClasses
import Definitions.hex_a7.hex_be.Def_QReadingCap_Examples
import Definitions.hex_07.hex_20.Def_QReadingCap_Bosonic

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3.

Proposition 1 (p. 5): "Any jointly covariant memory cell M_X = {R^x_{B′→B}}_{x∈X} is jointly
teleportation-simulable with respect to the set {R^x_{B′→B}(Φ_RB′)}_{x∈X} of resource states."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem proposition_1 {χ G β' β : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Group G]
    [Fintype G] [Fintype β'] [DecidableEq β'] [Nonempty β'] [Fintype β] [DecidableEq β]
    (U : G → Matrix β' β' ℂ) (V : G → Matrix β β ℂ) (hU : IsProjUnitaryRep U)
    (hV : IsProjUnitaryRep V) (hdesign : IsOneDesign U) (N : χ → WildeQIT.QChannel β' β)
    (hcov : ∀ x, IsCovariant (N x).apply U V) :
    IsJTS (cellOfQChannels N) (fun x => choiState (N x).apply) := by sorry

end QReadingCap
