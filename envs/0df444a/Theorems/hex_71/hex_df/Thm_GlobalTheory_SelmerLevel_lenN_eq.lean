-- Prove2me | Theorems.hex_71.hex_df.Thm_GlobalTheory_SelmerLevel_lenN_eq
-- name    : GlobalTheory.SelmerLevel.lenN_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:45:46.294843+00:00
-- url     : https://prove2.me/theorems/71dfaad6-b8b5-5044-bc37-ab951449ae58
-- title:
--   Selmer Level: len N eq
-- statement:
--   The Selmer Level construction uses the len N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L368-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L368-L374

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] [FaithfulSMul O O'] [Module.Finite O O']
  {ι : Type} [Fintype ι] {b : Module.Basis ι O O'}

theorem GlobalTheory.SelmerLevel.lenN_eq {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
    (S : Comp b A A') (l : ℕ) : Formalism.MainNotions.BlochKatoReduction.Gen.lenN O' l A' = Formalism.MainNotions.BlochKatoReduction.Gen.lenN O l A := by sorry
