-- Prove2me | Theorems.hex_ab.hex_23.Thm_GlobalTheory_residueField_exists_algebraMap_mul_eq
-- name    : GlobalTheory.residueField_exists_algebraMap_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:36:19.206538+00:00
-- url     : https://prove2.me/theorems/ab2389e3-0fab-5f87-9b22-33934707e6a1
-- title:
--   Global Theory: residue Field exists algebra Map mul eq
-- statement:
--   The Global Theory construction uses the residue Field exists algebra Map mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleActionOfFieldFibres.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleActionOfFieldFibres.lean#L17-L27

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_5f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleActionFractionFieldStatement
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGeneratorsResidueBasisStatement
import Definitions.hex_ea.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFreeOfMaximalIdealGeneratorStatement
import Definitions.hex_bd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleActionOfFieldFibres
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.residueField_exists_algebraMap_mul_eq (R : Type) [CommRing R] (p : Ideal R) [p.IsPrime]
    (k : p.ResidueField) : ∃ a s : R, algebraMap R p.ResidueField s ≠ 0 ∧
      algebraMap R p.ResidueField s * k = algebraMap R p.ResidueField a := by sorry
