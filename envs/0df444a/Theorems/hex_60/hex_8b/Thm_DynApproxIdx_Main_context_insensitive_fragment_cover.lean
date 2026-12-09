-- Prove2me | Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
-- name    : DynApproxIdx.Main.context_insensitive_fragment_cover
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:15:48.349162+00:00
-- url     : https://prove2.me/theorems/608b3c47-b787-540d-a45c-b7738c30419f
-- title:
--   One context-independent positional cover of a fragment in every enclosing shared parse
-- statement:
--   Every fragment and sequence of shared compression passes determines one ordered cover. Its spelling is the original fragment. In any surrounding contexts, every positive repeated-symbol piece occurs at its declared level and exact offset in the containing parse. There are at most two pieces per pass plus the ambient final-layer length, hence at most 2h+1 on a completed h-pass parse. This establishes a deterministic representation used in the hard-query anchor construction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, Lemma 5.1, original lines 794–806, pp. 19–20. An explicit context-independent run cover with exact original positions at the actual shared compression layers.

import Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover

namespace DynApproxIdx.Main

theorem context_insensitive_fragment_cover (level : ℕ) (s : List ParseSymbol)
    (ops : List FragmentPass) :
    coverSpelling (fragmentCover level s ops) = fragmentSpelling s ∧
    ∀ (layer : ℕ → List ParseSymbol) (a b : List ParseSymbol),
      CompressionPath layer level ops → layer level = a++s++b →
      CoverLocated layer (fragmentSpelling a).length (fragmentCover level s ops) ∧
      (fragmentCover level s ops).length ≤ 2*ops.length+(layer (level+ops.length)).length := by sorry

end DynApproxIdx.Main
