-- Prove2me | Theorems.hex_9d.hex_13.Thm_GlobalTheory_SelmerLevel_Comp_compat_span
-- name    : GlobalTheory.SelmerLevel.Comp.compat_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:44:45.768848+00:00
-- url     : https://prove2.me/theorems/9d136736-5399-569b-91d8-8c53a48f4c9d
-- title:
--   Comp: compat span
-- statement:
--   The Comp construction uses the compat span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L126-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L126-L150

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
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} [Fintype ι]
  (b : Module.Basis ι O O')
variable {b} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
open GlobalTheory.SelmerLevel.Comp
variable (S : Comp b A A')
variable {S}
variable (S)

theorem GlobalTheory.SelmerLevel.Comp.compat_span (T : Set A) : S.Compat (Submodule.span O T) (Submodule.span O' (S.inc '' T)) := by sorry
