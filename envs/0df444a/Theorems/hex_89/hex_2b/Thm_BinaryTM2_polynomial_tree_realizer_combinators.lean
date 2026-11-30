-- Prove2me | Theorems.hex_89.hex_2b.Thm_BinaryTM2_polynomial_tree_realizer_combinators
-- name    : BinaryTM2.polynomial_tree_realizer_combinators
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T19:59:40.081969+00:00
-- url     : https://prove2.me/theorems/892b2949-7e0a-5739-86a9-fb6d0935f1be
-- title:
--   Polynomial and linear cost rules for tree programs on binary stacks
-- statement:
--   Linear and polynomial bounds on tree realizers compose through projections, pairing, conditionals, and list traversal. Quantitative iteration and fold bounds account for the intermediate data and the cost of all updates. Structural list operations have polynomial cost.
-- source:
--   Binary stack-compiler development of EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility on Prove2Me (Apache-2.0). The same primitives implement bit-level integer feasibility in Lemma 5 of Koana and Kumabe, High-Multiplicity Bin Packing is FPT.

import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds

namespace BinaryTM2

theorem polynomial_tree_realizer_combinators :
    (∀ {α : Type} [inst : Coding α],
  PolyBound (appendList : Realizer (fun x : List α×List α => x.1++x.2))) ∧
    (∀ {β : Type} [inst : Coding β] {f : Bool × β → β}
  (R : Realizer f) (C q : ℕ),
  (∀ (x : Bool × β), R.time x ≤ C * (volume x + 1) ^ q) →
    ∀ (xs : List Bool) (acc : β) (z : ℕ),
      1 ≤ z →
        xs.length ≤ z →
          volume xs ≤ 5 * z →
            (∀ j ≤ xs.length,
                volume
                    (List.foldl (fun (b : β) (a : Bool) => f (a, b)) acc (List.take j xs)) ≤
                  12 * z) →
              R.fold.time (xs, acc) ≤ (C * 17 ^ q + 2000) * z ^ (q + 2)) ∧
    (∀ {α γ : Type} [inst : Coding α] [inst_1 : Coding γ]
  {p : α × γ → Bool} {P : Realizer p},
  PolyBound P →
    PolyBound (filterEnvironment P)) ∧
    (∀ {α : Type} [inst : Coding α],
  PolyBound (flattenList (α:=α))) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α × β → β} (R : Realizer f) (xs : List α) (b : β) (T V : ℕ),
  (∀ j ≤ xs.length,
      volume (List.foldl (fun (b : β) (a : α) => f (a, b)) b (List.take j xs)) ≤ V) →
    (∀ (j : ℕ) (hj : j < xs.length),
        R.time (xs[j], List.foldl (fun (b : β) (a : α) => f (a, b)) b (List.take j xs)) ≤ T) →
      R.foldTime b xs ≤ xs.length * (T + 20 * (volume xs + 2 * V + 1)) + 1) ∧
    (∀ {α : Type} [inst : Coding α] (L : List α),
  L.length ≤ volume L) ∧
    (Linear Realizer.and) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f g : α → β} {R : Realizer f} {S : Realizer g},
  Linear R →
    Linear S → Linear (R.choose S)) ∧
    (∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : β → γ}
  {R : Realizer f} {S : Realizer g},
  Linear R →
    Linear S → Linear (R.comp S)) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f f' : α → β} (R : Realizer f) (hf : ∀ (x : α), f x = f' x),
  Linear R → Linear (R.congr hf)) ∧
    (∀ {α : Type} [inst : Coding α],
  Linear (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2))) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  (b : β), Linear (Realizer.constant b : Realizer (fun _ : α => b))) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β],
  Linear (Realizer.fst : Realizer (Prod.fst : α×β → α))) ∧
    (∀ {α : Type} [inst : Coding α],
  Linear (Realizer.id : Realizer (id : α → α))) ∧
    (Linear Realizer.not) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α → β} (R : Realizer f) (C : ℕ),
  0 < C →
    (∀ (x : α), R.time x ≤ C * (volume x + 1)) →
      (∀ (x : α), volume (f x) ≤ C * (volume x + 1)) →
        Linear R) ∧
    (∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : α → γ}
  {R : Realizer f} {S : Realizer g},
  Linear R →
    Linear S → Linear (R.pair S)) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α → β} {R : Realizer f},
  Linear R → PolyBound R) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β],
  Linear (Realizer.snd : Realizer (Prod.snd : α×β → β))) ∧
    (∀ {α : Type} [inst : Coding α],
  PolyBound (listLength (α:=α))) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f g : α → β} {R : Realizer f} {S : Realizer g},
  PolyBound R →
    PolyBound S → PolyBound (R.choose S)) ∧
    (∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : β → γ}
  {R : Realizer f} {S : Realizer g},
  PolyBound R →
    PolyBound S → PolyBound (R.comp S)) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f f' : α → β} (R : Realizer f) (hf : ∀ (x : α), f x = f' x),
  PolyBound R → PolyBound (R.congr hf)) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α × β → β} {R : Realizer f},
  PolyBound R →
    ∀ (E : ℕ),
      (∀ (xs : List α) (b : β),
          ∀ j ≤ xs.length,
            volume (List.foldl (fun (b : β) (a : α) => f (a, b)) b (List.take j xs)) ≤
              E * (volume (xs, b) + 1)) →
        PolyBound R.fold) ∧
    (∀ {α : Type} [inst : Coding α] {f : α → α}
  {R : Realizer f},
  PolyBound R →
    ∀ (D : ℕ),
      (∀ (x : α), volume (f x) ≤ volume x + D) →
        PolyBound R.iterate) ∧
    (∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α × γ → β} {R : Realizer f},
  PolyBound R →
    PolyBound (mapEnvironment R)) ∧
    (∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α → β} {R : Realizer f},
  PolyBound R →
    PolyBound (mapList R)) ∧
    (∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : α → γ}
  {R : Realizer f} {S : Realizer g},
  PolyBound R →
    PolyBound S → PolyBound (R.pair S)) ∧
    (PolyBound Realizer.range) ∧
    (∀ {α : Type} [inst : Coding α],
  PolyBound (replicateList (α:=α))) ∧
    (∀ {α : Type} [inst : Coding α],
  PolyBound (Realizer.reverse : Realizer (fun L : List α => L.reverse))) ∧
    (∀ {α : Type} [inst : Coding α],
  Linear (tailList (α:=α))) := by sorry

end BinaryTM2
