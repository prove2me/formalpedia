-- Prove2me | Theorems.hex_9c.hex_4f.Thm_GlobalTheory_ExportCompare_eq_sIdx_of_isIdx
-- name    : GlobalTheory.ExportCompare.eq_sIdx_of_isIdx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:38:23.844553+00:00
-- url     : https://prove2.me/theorems/9c4f0227-710d-4b1d-b887-5f161dc50511
-- title:
--   Export Compare: eq s Idx of is Idx
-- statement:
--   The Export Compare construction uses the eq s Idx of is Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L94-L107

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {W : Type} [AddCommGroup W] [Module (FractionRing R) W] [Module R W]
  [IsScalarTower R (FractionRing R) W]

theorem GlobalTheory.ExportCompare.eq_sIdx_of_isIdx {l : ℕ} {V : Submodule (FractionRing R) W} {L₁ L₂ : Submodule R W} {x : ℝ}
    (h : ToricLatticeDenominators.IsIdx l V L₁ L₂ x) : x = Formalism.MainNotions.IntegralHeckeForms.sIdx l L₁ L₂ := by sorry
