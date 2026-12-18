-- Prove2me | Theorems.hex_91.hex_c6.Thm_OracleDistill_lemma_10
-- name    : OracleDistill.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:42.863424+00:00
-- url     : https://prove2.me/theorems/91c6b376-b4e1-5860-9b4c-0669d7137ff9
-- title:
--   Lemma 10 — index phase noise of the 2L queries commutes to a single channel before recovery
-- statement:
--   (Equivalent noise channel before recovery; arXiv:2609.31596v1, Lemma 10, p. 37). Suppose each noisy oracle factorizes as `Õ^{adv,Z}_f = E^Z_f ∘ O_f`, where `E^Z_f` is a channel on the index register admitting a Kraus representation in which each Kraus operator is a linear combination of `Z` strings. Then for all response error patterns `τ` and `σ`, the distilled oracle (B24) equals `Ô^{τ,σ}_f = Rec_OD ∘ ((E^Z_f)²)^{⊗L} ∘ Z^σ ∘ O_f^{⊗L} ∘ Agg ∘ Z^τ ∘ O_f^{⊗L} ∘ Enc_OD` (B25), where `(E^Z_f)² = E^Z_f ∘ E^Z_f` acts on the index register of each query block. Stated for every recovery map `Rec_I`, every threshold `w*` and every seed.
--
--   Differences from the source:
--   - generalization: the distilled oracle (B24) of the protocol, whose recovery satisfies (B22) and whose threshold is the protocol threshold → the identity (B25) for every linear map Rec_I, every threshold w* and every seed; reason: the identity only commutes Z-string Kraus operators past diagonal operations and never uses the recovery or the threshold; it specializes to the protocol
--   - encoding: E^Z_f admits a Kraus representation in which each Kraus operator is a linear combination of Z strings → IsChannel E^Z and E^Z = krausMap K with every K i ∈ zSpan n n (all Z strings on n qubits); reason: same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 10, p. 37

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 10** (Equivalent noise channel before recovery; arXiv:2609.31596v1, Lemma 10, p. 37).
Suppose each noisy oracle factorizes as `Õ^{adv,Z}_f = E^Z_f ∘ O_f`, where `E^Z_f` is a channel on
the index register admitting a Kraus representation in which each Kraus operator is a linear
combination of `Z` strings. Then for all response error patterns `τ` and `σ`, the distilled oracle
(B24) equals `Ô^{τ,σ}_f = Rec_OD ∘ ((E^Z_f)²)^{⊗L} ∘ Z^σ ∘ O_f^{⊗L} ∘ Agg ∘ Z^τ ∘ O_f^{⊗L} ∘ Enc_OD`
(B25), where `(E^Z_f)² = E^Z_f ∘ E^Z_f` acts on the index register of each query block.

Stated for every recovery map `Rec_I`, every threshold `w*` and every seed. -/
theorem lemma_10 {n m : ℕ} (Θs : Bits n → ℂ) (L : ℕ) (w : ℝ)
    (Rec : Superop (QI n L × Bits n) (Bits n)) (EZ : Superop (Bits n) (Bits n))
    (hEZ : IsChannel EZ) (j : ℕ) (K : Fin j → Matrix (Bits n) (Bits n) ℂ)
    (hK : EZ = krausMap K) (hKZ : ∀ i, K i ∈ zSpan n n) (f : Bits n → Bits m)
    (τ σ : Fin L → Bits m) :
    stage2 Θs L w Rec (idxNoisyOracle EZ f) τ σ =
      genDistilled Θs L w (piMap fun _ : Fin L => EZ ∘ₗ EZ) Rec τ σ f := by sorry

end OracleDistill
