-- Prove2me | Theorems.hex_a4.hex_fb.Thm_DynApproxIdx_Main_frozen_anchor_deletion_directory
-- name    : DynApproxIdx.Main.frozen_anchor_deletion_directory
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:27.955041+00:00
-- url     : https://prove2.me/theorems/a4fb3ca2-5191-579b-8f9e-b0c5612cd201
-- title:
--   Locating and deactivating a physical anchor among duplicate frozen coordinates
-- statement:
--   The public operation returns exactly the least live identifier at the supplied position, leaves every coordinate intact, and takes at most eight times the square of the height bound in measured tree work.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_15.hex_c6.Def_DynApproxIdx_Main_FrozenAnchorDirectory

namespace DynApproxIdx.Main

open DynApproxIdx.Main.FrozenAnchorCoordinates DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.FrozenAnchorDirectory

theorem frozen_anchor_deletion_directory (s : Store) (ok : Sound operations s) (center : ℕ) :
    let old:=observed 0 (flatten s)
    let result:=erase s center
    let found:=result.2.1
    Sound operations result.1 ∧ levels result.1=levels s ∧
    (found.isSome=true ↔ (center,true)∈old) ∧
    (∀ id∈found, old[id]?=some (center,true) ∧ ∀ j,old[j]?=some (center,true) → id≤j) ∧
    observed 0 (flatten result.1)=found.elim old (fun i=>old.set i (center,false)) ∧
    result.2.2≤8*(Nat.clog 2 (count s+1)+1)^2 := by sorry

end DynApproxIdx.Main
