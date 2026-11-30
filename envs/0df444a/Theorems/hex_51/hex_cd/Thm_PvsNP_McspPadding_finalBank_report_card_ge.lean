-- Prove2me | Theorems.hex_51.hex_cd.Thm_PvsNP_McspPadding_finalBank_report_card_ge
-- name    : PvsNP.McspPadding.finalBank_report_card_ge
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T07:49:03.158435+00:00
-- url     : https://prove2.me/theorems/51cd8781-b1d1-4d66-95f3-173b572e1abc
-- title:
--   A final saturated cofactor forces distinct deterministic reports
-- statement:
--   Fix an exact native Boolean gate budget s of at least two and a finite family of distinct payload tables, each having minimum size s. Partition the address variables into a nonempty selector block and a payload block. On every selector assignment except the all-true assignment the full table repeats an old payload, and the all-true bank uses an independently chosen final payload from the same family. Suppose a deterministic report of the old payload and the final payload determine whether the full table fits s gates. Then the number of possible report values is at least the size of the payload family.
-- source:
--   Exact MCSP with saturated cofactors and a single late payload bank.

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

theorem PvsNP.McspPadding.finalBank_report_card_ge {n k m s : ℕ} {Family Report : Type}
    [Fintype Family] [Fintype Report]
    (split : Fin n ≃ Fin k ⊕ Fin m) (hasSelector : 0 < k) (enough : 2 ≤ s)
    (g : Family → Table m) (distinct : Function.Injective g)
    (exactSize : ∀ v, gateBound (g v) s ∧ ¬gateBound (g v) (s-1))
    (report : Family → Report) (accepts : Report → Table m → Prop)
    (correct : ∀ v w, accepts (report v) (g w) ↔
      gateBound (by
        classical
        exact fun a =>
          (if ∀ j : Fin k, a (split.symm (.inl j)) = true then g w else g v)
            (fun i => a (split.symm (.inr i)))) s) :
    Fintype.card Family ≤ Fintype.card Report := by sorry
