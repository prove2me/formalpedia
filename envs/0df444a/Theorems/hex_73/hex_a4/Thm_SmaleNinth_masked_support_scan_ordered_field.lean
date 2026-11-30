-- Prove2me | Theorems.hex_73.hex_a4.Thm_SmaleNinth_masked_support_scan_ordered_field
-- name    : SmaleNinth.masked_support_scan_ordered_field
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:33:58.056982+00:00
-- url     : https://prove2.me/theorems/73a41b30-ad1c-510b-8409-d4f17c31c3ae
-- title:
--   Run LP support deletion over real coefficients using a native decision program
-- statement:
--   Given a fixed native Boolean program for the support queries, the actual greedy search invokes it in the live caller context. The final mask is exactly the abstract greedy deletion mask. The original equations and caller context are preserved, and native scratch memory stays in its reserved window.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/PhysicalSupport.lean

import Definitions.hex_0f.hex_f6.Def_OAILP_Recovery_SupportBundleContext
import Definitions.hex_01.hex_b4.Def_OAILP_Recovery_SupportContext
import Definitions.hex_56.hex_2e.Def_OAILP_RAM_CallableWindow
import Definitions.hex_d4.hex_b1.Def_OAILP_RAM_CallableReentrant

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery

theorem SmaleNinth.masked_support_scan_ordered_field {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {h m : ℕ} (E : Matrix (Fin h) (Fin (m+1)) K) (side : Bool)
    (check : Program) (steps src cap : ℕ) (oracle : Finset (Fin (m+1)) → Bool)
    (native caller : Memory K) (outside : 256 ≤ src) (two : 2 ≤ cap) (size : h*(m+1)+(m+1) ≤ cap)
    (old : Footprint (cap-1) (native.atPC 0)) (current : SupportBundle.Context E side src cap caller)
    (space : ∀ S, nativeWindow check [h,m+1] (MaskedInput.bundle E S) + steps ≤ cap-1)
    (works : ∀ S, ∃ k ≤ steps, ∃ tr : Fin (k+1) → State K,
      Trace check (start [h,m+1] (MaskedInput.bundle E S)) k tr ∧
      (tr (Fin.last k)).output = some (oracle S).toNat) :
    let call := Fragment.stage (.invoke check 2 (Odd.sink (.index 154)))
    let bound := 19*cap+225+(2*steps+2)
    let base := src+h*(m+1)
    ∃ next out, (SupportRAM.markedSearch call).Run (fun _ : K => True)
      (Odd.memory native caller) (4*(5*(m+1)+7)+(m*(bound+34)+1)) (Odd.memory next out) ∧
      Footprint (cap-1) (next.atPC 0) ∧ SupportBundle.Context E side src cap out ∧
      SupportRAM.Frame base (m+1) caller out ∧
      SupportRAM.Layout out base (m+1) (deleteCoordinates oracle ((List.finRange (m+1)).erase 0) Finset.univ).1 := by sorry
