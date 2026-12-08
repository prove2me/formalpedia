-- Prove2me | Theorems.hex_58.hex_23.Thm_KurodaLBA_remark_p219_relative
-- name    : KurodaLBA.remark_p219_relative
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:59.801193+00:00
-- url     : https://prove2.me/theorems/582382d5-c4b9-5c99-87de-da1837c25593
-- title:
--   Remark (Section 2, p. 219): relative acceptance or rejection can be made absolute, preserving determinism
-- statement:
--   Let $V_1$ be a finite alphabet, $L\subseteq V_1^*$, and $M$ a linear-bounded automaton whose finite vocabulary $V$ contains $V_1$. If $M$ accepts $L$ relative to the input alphabet $V_1$ (a string over $V_1$ is accepted by $M$ just when it is in $L$), then some linear-bounded automaton accepts $L$ absolutely, and a deterministic one if $M$ is deterministic. Likewise, if $M$ rejects $L$ relative to $V_1$, then some linear-bounded automaton rejects $L$ absolutely (its rejected language is exactly $L$), deterministic if $M$ is.
--
--   Differences from the source:
--   - encoding: an automaton with vocabulary V ⊇ V₁ accepts L ⊆ V₁* → ∃ finite Γ, injective ι : α → Γ and M over Γ with accepted(M) = {ι(w) | w ∈ L}; reason: the inclusion V₁ ⊆ V is an injection; absolute acceptance (strings over V outside V₁* are not accepted) as defined on p. 209; same instances
--   - reading: multivalued behavior function μ (p. 209); deterministic = Myhill's function μ : V′ × Σ → V′ × Σ × {−1, 0, 1} (p. 208) → μ a s is a nonempty set of moves; deterministic means μ a s is a singleton; reason: a multivalued function is defined at every argument (Myhill's deterministic μ is total); a computation therefore ends only by leaving the tape, as on p. 209
--   - encoding: boundary symbol # ∉ V, V′ = V ∪ {#}, tape #x#, moves k ∈ {−1, 0, 1} → Option Γ with none = #, tape none :: map some x ++ [none], Dir with toInt ∈ {−1, 0, 1}; leaving the tape = moving to position −1 or |x| + 2; reason: Lean convention; same machines and computations
-- source:
--   Kuroda, Inform. Control 7 (1964), Remark (Section 2, p. 219): relative and absolute acceptance, p. 219

import Mathlib
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance

namespace KurodaLBA

/-- Remark (Section 2, p. 219), Kuroda, Inform. Control 7 (1964) — relative and absolute
acceptance: if `L ⊆ V₁*` is accepted (rejected) relative to the input alphabet `V₁` by a
linear-bounded automaton `M` whose vocabulary contains `V₁`, then some linear-bounded automaton
accepts (rejects) `L` absolutely, and it can be taken deterministic if `M` is. -/
theorem remark_p219_relative {α Γ : Type} [Fintype α] [Fintype Γ] (ι : α → Γ)
    (hι : Function.Injective ι) (M : LBA Γ) (L : Language α) :
    (M.AcceptsRel ι L → LBAAccepts L ∧ (M.Deterministic → DLBAAccepts L)) ∧
      (M.RejectsRel ι L → LBARejects L ∧ (M.Deterministic → DLBARejects L)) := by sorry

end KurodaLBA
