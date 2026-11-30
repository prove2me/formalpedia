-- Prove2me | Theorems.hex_bf.hex_cf.Thm_SmaleNinth_numeric_resident_workspace_ordered_field
-- name    : SmaleNinth.numeric_resident_workspace_ordered_field
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:06:57.068168+00:00
-- url     : https://prove2.me/theorems/bfcf2633-4726-533a-97f5-af516c790ec2
-- title:
--   Initialize the native numerical proxy workspace over any ordered field
-- statement:
--   Run the existing resident workspace initializer with arbitrary ordered-field scalar data. It allocates the numerical comparison row and symbolic query workspace within the original dimension and address clock, retaining the cached magnitudes, numerators and flags and all scalar data.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Compression/SignWireInitialResident.lean

import Definitions.hex_ea.hex_6a.Def_OAILP_Compression_SignWireInitialResidentTerms
import Definitions.hex_df.hex_e1.Def_OAILP_Compression_SymbolicWorkspaceAddress

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.Compression
open OAI.Optimization.LinearProgramming.Compression.MinorProxyCache
open OAI.Optimization.LinearProgramming.Compression.SignWire

theorem SmaleNinth.numeric_resident_workspace_ordered_field {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n fuel precision limit : ℕ} {L : Buffers} {magnitudes : ℕ → K}
    (m : Memory K) (P : K → Prop) (safe : m.AllData P)
    (cache : StableCache m L n fuel precision magnitudes) (bounded : ∀ i, m.index i ≤ limit) :
    ∃ steps t, steps ≤ initialResidentClock limit n fuel ∧ Block.Eval (Memory.AllData P) initialResidentBlock m steps t ∧
      StableCache t L n fuel precision magnitudes ∧ t.data = m.data ∧
      t.index 60 = symbolicQueryCap n fuel+1 ∧ t.index 67 = initialResidentRow L n ∧
      t.index 97 = initialResidentRow L n+n+1 ∧ t.index 68 = initialResidentRow L n+n+1 ∧
      (∀ i, 98 ≤ i → t.index i = m.index i) := by sorry
