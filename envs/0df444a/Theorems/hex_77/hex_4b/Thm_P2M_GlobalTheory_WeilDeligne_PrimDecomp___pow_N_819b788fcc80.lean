-- Prove2me | Theorems.hex_77.hex_4b.Thm_P2M_GlobalTheory_WeilDeligne_PrimDecomp___pow_N_819b788fcc80
-- name    : P2M_GlobalTheory_WeilDeligne_PrimDecomp___pow_N_819b788fcc80
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:54:35.047226+00:00
-- url     : https://prove2.me/theorems/774b98cb-56de-5780-b4ab-6fac7e9ddf7a
-- title:
--   P2 M Global Theory Weil Deligne Prim Decomp   pow N 819b788fcc80: P2 M Global Theory Weil Deligne Prim Decomp   pow N 819b788fcc80
-- statement:
--   The P2 M Global Theory Weil Deligne Prim Decomp   pow N 819b788fcc80 construction uses the P2 M Global Theory Weil Deligne Prim Decomp   pow N 819b788fcc80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedTopWeightStrand.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedTopWeightStrand.lean#L36-L41

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_95.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedTopWeightStrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
noncomputable section
open TensorProduct Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem P2M_GlobalTheory_WeilDeligne_PrimDecomp___pow_N_819b788fcc80 (a : WDRep h V) (σ : Weil h) (j : ℕ) (v : V) :
    a.ρ σ ((a.N ^ j) v) = (((normV w : ℕ) : ℂ) ^ deg σ) ^ j • (a.N ^ j) (a.ρ σ v) := by sorry

alias «GlobalTheory».«WeilDeligne».«PrimDecomp».«ρ_pow_N» := P2M_GlobalTheory_WeilDeligne_PrimDecomp___pow_N_819b788fcc80
