-- Prove2me | Theorems.hex_b8.hex_63.Thm_GlobalTheory_WeilDeligne_PrimDecomp_isCompl_strand_lowPart
-- name    : GlobalTheory.WeilDeligne.PrimDecomp.isCompl_strand_lowPart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:48:54.809065+00:00
-- url     : https://prove2.me/theorems/b8634091-2fbb-5c1e-b1a5-360fac5fb702
-- title:
--   Prim Decomp: is Compl strand low Part
-- statement:
--   The Prim Decomp construction uses the is Compl strand low Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveStrandComplementLefschetz.lean#L11-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveStrandComplementLefschetz.lean#L11-L99

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_3f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveStrandComplementLefschetz
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp
  GlobalTheory.LocLanglands Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp

theorem GlobalTheory.WeilDeligne.PrimDecomp.isCompl_strand_lowPart (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U : ℤ → Submodule ℂ V) (N : Module.End ℂ V) (m : ℕ) (hi : iSupIndep U)
    (ht : ⨆ i, U i = ⊤) (hN : ∀ d, ∀ v ∈ U d, N v ∈ U (d + 2))
    (hb : ∀ i : ℕ, Set.BijOn (N ^ i) (U (-(i : ℤ))) (U i))
    (hm : ∀ k : ℤ, (m : ℤ) < k → U k = ⊥) :
    IsCompl (strand N (U (-(m : ℤ))) m) (lowPart U N m) := by sorry
