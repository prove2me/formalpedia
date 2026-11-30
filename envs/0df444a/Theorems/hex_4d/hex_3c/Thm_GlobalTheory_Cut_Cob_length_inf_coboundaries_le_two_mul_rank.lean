-- Prove2me | Theorems.hex_4d.hex_3c.Thm_GlobalTheory_Cut_Cob_length_inf_coboundaries_le_two_mul_rank
-- name    : GlobalTheory.Cut.Cob.length_inf_coboundaries_le_two_mul_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:42:16.826565+00:00
-- url     : https://prove2.me/theorems/4d3c8bc6-dee6-43d3-a56c-f4e962e709d0
-- title:
--   Cob: length inf coboundaries le two mul rank
-- statement:
--   The Cob construction uses the length inf coboundaries le two mul rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L79-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L79-L94

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Cob

theorem GlobalTheory.Cut.Cob.length_inf_coboundaries_le_two_mul_rank {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Γ : Type} [Group Γ]
    [TopologicalSpace Γ] {k : ℕ} (σ : Representation O Γ (KOG O k)) (C : Submodule O (Γ → KOG O k)) (a : O)
    (h : ∀ w, d0 σ w ∈ C → (a * a) • w = 0) :
    Module.length O ↥(C ⊓ (ReciprocityTheory.Gal.B1 σ : Submodule O (Γ → KOG O k))) ≤
      ((2 * k : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
