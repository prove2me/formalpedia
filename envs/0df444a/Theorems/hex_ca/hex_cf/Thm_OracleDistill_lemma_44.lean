-- Prove2me | Theorems.hex_ca.hex_cf.Thm_OracleDistill_lemma_44
-- name    : OracleDistill.lemma_44
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:53.078477+00:00
-- url     : https://prove2.me/theorems/cacf7eb3-3a2b-581c-bd27-a19921b575d6
-- title:
--   Lemma 44 — depolarizing channel: unitary covariance and commutation with dephasing
-- statement:
--   (Commutation properties of the depolarizing channel; arXiv:2609.31596v1, Lemma 44, p. 94). The single-qubit depolarizing channel `D_p` of Eq. (12) satisfies: 1. `D_p` is unitarily covariant, `D_p(UρU†) = U D_p(ρ) U†` for every single-qubit unitary `U`; 2. `D_p` commutes with the single-qubit completely dephasing channel in any basis (basis `{V|0⟩, V|1⟩}`, `V` unitary). (Every real `p`, every `2 × 2` matrix `ρ`.)
--
--   Differences from the source:
--   - generalization: the depolarizing channel D_p (p ∈ [0,1]); completely dephasing channel in any basis → every real p; dephasing in the basis {V|0⟩, V|1⟩} for every unitary V; reason: D_p(ρ) = (1 − 4p/3)ρ + (2p/3)tr(ρ)I holds for every p; specializes to p ∈ [0,1]
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 44, p. 94

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 44** (Commutation properties of the depolarizing channel; arXiv:2609.31596v1, Lemma 44,
p. 94). The single-qubit depolarizing channel `D_p` of Eq. (12) satisfies: 1. `D_p` is unitarily
covariant, `D_p(UρU†) = U D_p(ρ) U†` for every single-qubit unitary `U`; 2. `D_p` commutes with the
single-qubit completely dephasing channel in any basis (basis `{V|0⟩, V|1⟩}`, `V` unitary).
(Every real `p`, every `2 × 2` matrix `ρ`.) -/
theorem lemma_44 (p : ℝ) :
    (∀ U ∈ Matrix.unitaryGroup Bool ℂ, ∀ ρ : Matrix Bool Bool ℂ,
      depol p (U * ρ * Uᴴ) = U * depol p ρ * Uᴴ) ∧
    (∀ V ∈ Matrix.unitaryGroup Bool ℂ,
      krausMap (fun i : Bool => V * proj (ket i) * Vᴴ) ∘ₗ depol p =
        depol p ∘ₗ krausMap (fun i : Bool => V * proj (ket i) * Vᴴ)) := by sorry

end OracleDistill
