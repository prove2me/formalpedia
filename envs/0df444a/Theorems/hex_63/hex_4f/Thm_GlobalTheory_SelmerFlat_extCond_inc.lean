-- Prove2me | Theorems.hex_63.hex_4f.Thm_GlobalTheory_SelmerFlat_extCond_inc
-- name    : GlobalTheory.SelmerFlat.extCond_inc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:07.955129+00:00
-- url     : https://prove2.me/theorems/634f0a73-785e-50f5-9ab3-545de5c4e6f8
-- title:
--   Selmer Flat: ext Cond inc
-- statement:
--   The Selmer Flat construction uses the ext Cond inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L557-L565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L557-L565

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O₀ O O' : Type} [CommRing O₀] [IsDomain O₀] [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']
  [Algebra O O'] (f : O₀ →+* O) (hf : Function.Injective f) (hg : Function.Injective (algebraMap O O'))
  {ι : Type} {b : ι → O'} {k : ℕ} (S : Comp O b (KOG O k) (KOG O' k))
  (hS : S.inc = (pushKO (algebraMap O O') hg k).toAddMonoidHom)
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  (ρ₀ : Representation O₀ Γ (KOG O₀ k)) (L₀ : Submodule O₀ (H1 ρ₀))
  {ρ : Representation O Γ (KOG O k)} {ρ' : Representation O' Γ (KOG O' k)}
include hS

theorem GlobalTheory.SelmerFlat.extCond_inc (hi : ∀ g m, S.inc (ρ g m) = ρ' g (S.inc m)) (x : H1 ρ)
    (hx : x ∈ extCond f hf ρ₀ L₀ ρ) :
    mapH S.inc hi x ∈ extCond ((algebraMap O O').comp f) (hg.comp hf) ρ₀ L₀ ρ' := by sorry
