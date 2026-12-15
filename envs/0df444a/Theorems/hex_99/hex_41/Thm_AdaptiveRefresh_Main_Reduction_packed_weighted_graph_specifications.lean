-- Prove2me | Theorems.hex_99.hex_41.Thm_AdaptiveRefresh_Main_Reduction_packed_weighted_graph_specifications
-- name    : AdaptiveRefresh.Main.Reduction.packed_weighted_graph_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:18:57.170744+00:00
-- url     : https://prove2.me/theorems/99414aeb-3fe6-5aa8-aab7-088490119bee
-- title:
--   Correctness of inserting and deleting edges in packed weighted storage
-- statement:
--   The instruction blocks maintain the packed edge identities, endpoints, and weights. Their output is the prior graph with the specified edge inserted or deleted.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_1a.hex_23.Def_AdaptiveRefresh_Main_Reduction_PackedWeightedGraph

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

open private packedInsertState packedInsertNatural from Definitions.hex_1a.hex_23.Def_AdaptiveRefresh_Main_Reduction_PackedWeightedGraph

namespace AdaptiveRefresh.Main.Reduction

theorem packed_weighted_graph_specifications :
  (∀ (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id : ℕ),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    final.nm = Function.update (exactDeleteMemory nm base id) (base + id) 0 ∧
      final.rm = Function.update rm (nm (base + id) - 1) (rm (nm 0 - 1)) ∧
      final.pc = 28 ∧ final.halted = false) ∧
  (∀ (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id slot : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = slot + 1) (hslot : slot < nm 0),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).length = nm 0 - 1 ∧
      ∀ i < nm 0 - 1, (readOutput final)[i]? =
        (readOutput initial)[if i = slot then nm 0 - 1 else i]?) ∧
  (∀ (s : ArithmeticState) (base id slot : ℕ)
    (hbase : 3 * s.nm 0 < base) (hpos : s.nm (base + id) = slot + 1)
    (hslot : slot < s.nm 0) (hId : ((readOutput s)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s).map Edge.id).Nodup),
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
    let final := (arithmeticStep packedWeightedDelete)^[28] initial
    (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id)) ∧
  (∀ (s : ArithmeticState) (base : ℕ) (e : Edge),
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    final.nm = packedInsertNatural s.nm base e ∧
      final.rm = Function.update s.rm (s.nm 0) e.weight ∧
      final.pc = 14 ∧ final.halted = false) ∧
  (∀ (s : ArithmeticState) (base : ℕ) (e : Edge)
    (hBase : 3 * (s.nm 0 + 1) < base),
    let final := (arithmeticStep packedWeightedInsert)^[14] (packedInsertState s base e)
    readOutput final = readOutput s ++ [e]) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base : ℕ) (hb : s.nr 2 = base) (e : Edge)
    (hid : s.nr 3 = e.id) (hu : s.nr 8 = e.u) (hv : s.nr 9 = e.v) (hw : s.rr 0 = e.weight)
    (hcap : 3*(s.nm 0+1) < base),
    let f := (arithmeticStep packedWeightedInsert)^[14] s
    f.pc = 14 ∧ f.halted = false ∧ readOutput f = readOutput s ++ [e] ∧
    (∀ id, f.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)) ∧
    (∀ i, i ≤ 3 ∨ 11 < i → f.nr i = s.nr i) ∧ f.rr = s.rr) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h1 : s.nr 1 = 1) (base id : ℕ) (hb : s.nr 2 = base)
    (hid : s.nr 3 = id),
    let f := (arithmeticStep packedWeightedDelete)^[28] s
    f.pc = 28 ∧ f.halted = false ∧
      f.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0 ∧
      f.rm = Function.update s.rm (s.nm (base+id)-1) (s.rm (s.nm 0-1)) ∧
      (∀ i, i ≤ 3 ∨ 19 < i → f.nr i = s.nr i)) := by sorry

end AdaptiveRefresh.Main.Reduction
