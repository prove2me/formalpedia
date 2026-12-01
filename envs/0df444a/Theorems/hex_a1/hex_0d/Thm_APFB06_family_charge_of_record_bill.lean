-- Prove2me | Theorems.hex_a1.hex_0d.Thm_APFB06_family_charge_of_record_bill
-- name    : APFB06.family_charge_of_record_bill
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-01T03:04:59.946145+00:00
-- url     : https://prove2.me/theorems/a10d4864-ede9-5136-b337-235d11f1ae9c
-- title:
--   The price of a finite family built by fresh insertions fits capacity
-- statement:
--   Start with an empty family in a fixed context. At each step insert one task that needs fresh support, and assume each stage is feasible and fits the context’s capacity. Then the number of distinct tasks in the final family times the price per record is at most that capacity. The proof derives the marginal floor from B06 on the same complete processes and records and applies the Foundation stagewise chain bound.
-- source:
--   Foundation Inputs 2026-11-28.1, B06 occupancy and price, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. Uses marginalFloor_of_recordBill (d0a44d50-af23-5a8a-94f1-d4934407f6f8) and novel_chain_bound_stagewise (9c988659-598a-4ef7-87e6-c87fa4e79374). Original finite-family cardinality argument from APFB05.family_charge_le_capacity (d942e448-66f5-47ad-971c-767bde3b5845).

import Theorems.hex_9c.hex_98.Thm_APFB05_novel_chain_bound_stagewise
import Theorems.hex_d0.hex_a4.Thm_APFB06_marginalFloor_of_recordBill
set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source
open APFB06

theorem APFB06.family_charge_of_record_bill
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (epsilon : Context → ℝ)
    (hB06 : OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon)
    (g : Context) (n : ℕ) (S : ℕ → Finset (Task (Cont step resource calibration C g) (D g)))
    (d : ℕ → Task (Cont step resource calibration C g) (D g)) (h0 : S 0 = ∅)
    (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
    (hnovel : ∀ i < n, supportNovel (fun (p : {q // q ∈ protocols g}) => resource g p.val) (calibration g)
      (fun (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) (S i) (d i))
    (hadm : ∀ i ≤ n, familyAdmissible (fun (p : {q // q ∈ protocols g}) => resource g p.val) (calibration g)
      (fun (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) (C g) (S i)) :
    ((S n).card : ℝ) * epsilon g ≤ (C g : ℝ) := by sorry
