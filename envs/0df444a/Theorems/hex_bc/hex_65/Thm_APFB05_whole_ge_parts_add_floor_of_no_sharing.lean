-- Prove2me | Theorems.hex_bc.hex_65.Thm_APFB05_whole_ge_parts_add_floor_of_no_sharing
-- name    : APFB05.whole_ge_parts_add_floor_of_no_sharing
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-14T19:05:24.96442+00:00
-- url     : https://prove2.me/theorems/bc659573-41c4-4e22-89b2-5278f6e7a355
-- title:
--   Nonpositive sharing gives the full floor over separate costs
-- statement:
--   Under guarded B05, tested support novelty and ledger admissibility before and after insertion, assume k(S)+k(T)<=k(S union T), equivalently sharedCost(S,T)<=0. Then k(S)+k(T)+epsilon<=k(insert r (S union T)). Equality of shared cost to zero is not required.
--
--   **Application under Foundation Inputs 2026-11-28.1.** On the full original tested domain, the [proof from B06](https://prove2.me/theorems/d0a44d50-af23-5a8a-94f1-d4934407f6f8) supplies the marginal floor on the same protocols, maintained records, service data, capacity and per-record price. Every task in that domain meets the testedness condition. The union and its extension must be admissible, and the added task must need fresh support over the union. The sum of the two separate family costs must be at most the cost of their union.
-- source:
--   Theorems/Thm_APFB05_relation_residue.lean:96

import Definitions.hex_ba.hex_bb.Def_APF_B05_DeclaredInput_r2
import Definitions.hex_92.hex_20.Def_APFPaper5_K1_SharedCost

import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Source APFPaper5.K1


variable {Context : Type*} {D P R Record : Context → Type*} [∀ g, DecidableEq (D g)]
  (wholeResource : (g : Context) → P g → R g)
  (calibration : (g : Context) → R g → NNReal)
  (maintained : (g : Context) → P g → Set (Record g))
  (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
  (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
  (tested : (g : Context) → D g → Prop)
  (C epsilon : Context → ℝ)

theorem APFB05.whole_ge_parts_add_floor_of_no_sharing
    (hB05 : APFB05.MarginalFloor wholeResource calibration maintained sufficient usesToRealize
      tested C epsilon)
    (g : Context) (S T : Finset (D g)) (r : D g) (htested : tested g r)
    (hU : familyAdmissible (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (C g) (S ∪ T))
    (hW : familyAdmissible (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (C g) (insert r (S ∪ T)))
    (hnew : supportNovel (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (S ∪ T) r)
    (hind : familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) S +
      familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) T ≤
      familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) (S ∪ T)) :
    familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) S +
      familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) T + epsilon g ≤
      familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) (insert r (S ∪ T)) := by sorry
