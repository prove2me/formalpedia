-- Prove2me | Theorems.hex_aa.hex_57.Thm_GlobalTheory_SelmerLevel_divComp_inc
-- name    : GlobalTheory.SelmerLevel.divComp_inc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:32:50.087875+00:00
-- url     : https://prove2.me/theorems/aa579d16-96d5-5e72-9785-a220a40b917a
-- title:
--   Selmer Level: div Comp inc
-- statement:
--   The Selmer Level construction uses the div Comp inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L268-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L268-L270

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O']
  [FaithfulSMul O O'] [Module.Finite O O'] {ι : Type} [Fintype ι] (b : Module.Basis ι O O')
attribute [local instance] FractionRing.liftAlgebra

theorem GlobalTheory.SelmerLevel.divComp_inc {r : ℕ} (y : Fin r → FractionRing O) (j : Fin r) :
    (divComp b r).inc (fun j => Submodule.Quotient.mk (y j)) j =
      Submodule.Quotient.mk (algebraMap (FractionRing O) (FractionRing O') (y j)) := by sorry
