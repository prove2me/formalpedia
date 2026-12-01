-- Prove2me | Theorems.hex_c4.hex_eb.Thm_KKPSpectral_BN_mem_span_single_pair_support
-- name    : KKPSpectral.BN.mem_span_single_pair_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:29.104557+00:00
-- url     : https://prove2.me/theorems/c4eb4ea9-d3f2-5234-9542-c63c72af6898
-- title:
--   BN: mem span single pair support
-- statement:
--   The BN construction uses the mem span single pair support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L291-L295
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L291-L295

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.mem_span_single_pair_support {i j : n} {x : n → ℝ}
    (hx : x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)))
    {v : n} (hvi : v ≠ i) (hvj : v ≠ j) : x v = 0 := by sorry

alias «BN».«mem_span_single_pair_support» := KKPSpectral.BN.mem_span_single_pair_support
