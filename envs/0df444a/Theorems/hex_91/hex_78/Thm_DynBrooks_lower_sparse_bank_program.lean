-- Prove2me | Theorems.hex_91.hex_78.Thm_DynBrooks_lower_sparse_bank_program
-- name    : DynBrooks.lower_sparse_bank_program
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:43:45.024178+00:00
-- url     : https://prove2.me/theorems/91780f44-efbe-58cc-84c7-5610f8eb14ca
-- title:
--   Physical word-RAM lowering of a direct sparse-bank program
-- statement:
--   Compile any fixed direct banked program to the ordinary one-memory word RAM. Across all tapes, every completed output comes from the source operation. Given sufficient address capacity throughout the prefix and a height bound for this operation, first-completion time grows by at most a quadratic logarithmic factor and peak nonzero memory by a linear factor. The intended implementation uses a packed ordered dictionary of occupied addresses with deletion and relocation, the verified unsigned comparison primitive, and the erase block.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Problem-independent sparse-memory implementation detail for Appendix A; the state of multiple independent word-RAM copies is represented on one physical machine.

import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine
import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare
import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep

namespace DynBrooks

theorem lower_sparse_bank_program (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
    (herase : DynApproxIdx.Main.EraseBlockSpec) (L : BankProgram) (hdirect : L.direct) :
    ∃ (P : Program) (C : ℝ) (E w₀ : ℕ), 0 ≤ C ∧ ∀ w : ℕ, w₀ ≤ w →
      ∀ (ω : ℕ → BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ),
      (∀ out, DynApproxIdx.Main.opOutput P ω inp ops j = some out →
        bankOutput L ω inp ops j = some out) ∧
      ∀ (T S : ℝ) (h : ℕ),
        BankTrace L ω inp ops j (fun _ z => E+(E+1)*(z+1) < 2^(w-1)) →
        BankTrace L ω inp ops j (fun i z => i = j → Nat.clog 2 (z+2) ≤ h) →
        BankWithin L ω inp ops j T S →
        DynApproxIdx.Main.WithinBounds P ω inp ops j
          (C * ((h:ℝ)+1)^2 * (1+T)) (C * (1+S)) := by sorry

end DynBrooks
