-- Prove2me | Theorems.hex_d2.hex_7f.Thm_QReadingCap_remark_1
-- name    : QReadingCap.remark_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:59.430489+00:00
-- url     : https://prove2.me/theorems/d27f1e55-addb-5a26-890b-2aaba0468f66
-- title:
--   Remark 1 — jointly teleportation-simulable (in particular jointly covariant) memory cells are environment-parametrized
-- statement:
--   1. Every jointly teleportation-simulable memory cell (more generally, every family of maps that is jointly teleportation-simulable on states) with resource states $\{\omega^x_{RB}\}$ is environment-parametrized with environment states $\{\omega^x_{RB}\}$ (environment $E=RB$).
--   2. Every jointly covariant memory cell $\{\mathcal R^x_{B'\to B}\}$ of finite-dimensional channels is environment-parametrized with environment states $\{(\mathrm{id}_R\otimes\mathcal R^x)(\Phi_{RB'})\}$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - generalization: memory cell {N^x} (atom 1); {R^x} channels (atom 2) → atom 1: any family of maps N : Cell χ β' β; atom 2: WildeQIT.QChannel family; reason: atom 1 needs no channel property: joint teleportation simulability fixes N^x on states, and the conclusion constrains N^x only on states; a family of channels (the source's memory cell) is the special case
--   - reading: jointly covariant (Definition 5) → IsJointlyCovariant: one finite group, one one-design U and one V, all channels covariant w.r.t. (U, V); reason: as in Proposition 1
--   - encoding: LOCC channel L_{B′RB→B} for the cut RB′|B (Definition 4) → IsLOCCToBob: published WildeQIT.EntManip.IsLOCC (finite-dimensional systems) followed by discarding Alice's final system; reason: the rounds (II.22)–(II.23) as printed; the output of L is Bob's B, so Alice's remaining systems are traced out (a local operation)
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Remark 1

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

Remark 1 (p. 5): "Any jointly teleportation-simulable memory cell with associated resource
states {ω^x_RB}_{x∈X} is environment-parametrized with {ω^x_RB}_{x∈X} being the associated
environment states [...]. This implies that all jointly covariant memory cells are also
environment-parametrized with associated environment states {R^x_{B′→B}(Φ_RB′)}_{x∈X}."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem remark_1 :
    (∀ (χ ρR β' β : Type) [Fintype χ] [Fintype ρR] [DecidableEq ρR] [Fintype β'] [DecidableEq β']
        [Fintype β] [DecidableEq β] (N : Cell χ β' β) (ω : χ → Matrix (ρR × β) (ρR × β) ℂ),
        IsJTS N ω → IsEnvParam N ω) ∧
    (∀ (χ β' β : Type) [Fintype χ] [Fintype β'] [DecidableEq β'] [Nonempty β'] [Fintype β]
        [DecidableEq β] (N : χ → WildeQIT.QChannel β' β),
        IsJointlyCovariant (cellOfQChannels N) →
          IsEnvParam (cellOfQChannels N) (fun x => choiState (N x).apply)) := by sorry

end QReadingCap
