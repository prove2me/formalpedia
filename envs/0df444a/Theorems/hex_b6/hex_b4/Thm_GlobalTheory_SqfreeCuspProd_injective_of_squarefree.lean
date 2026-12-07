-- Prove2me | Theorems.hex_b6.hex_b4.Thm_GlobalTheory_SqfreeCuspProd_injective_of_squarefree
-- name    : GlobalTheory.SqfreeCuspProd.injective_of_squarefree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:00:44.60518+00:00
-- url     : https://prove2.me/theorems/b6b43863-cb52-5b6c-8e3b-2c43920210ad
-- title:
--   Sqfree Cusp Prod: injective of squarefree
-- statement:
--   The Sqfree Cusp Prod construction uses the injective of squarefree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquarefreeLabelIsCuspidalParabolicProductCharact.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquarefreeLabelIsCuspidalParabolicProductCharact.lean#L22-L32

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_ee.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HarishChandraLabels_Basics
import Definitions.hex_d0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrrRepHarishChandraDistinctCuspidalLabelsStatement
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionCuspidalParabolicProductStatement
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonotoneBlocksSameHarishChandraCharacterStatement
import Definitions.hex_32.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeLabelIsCuspidalParabolicProductCharact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES
noncomputable section
open GlobalTheory GlobalTheory.SqfreeCuspProd

theorem GlobalTheory.SqfreeCuspProd.injective_of_squarefree {R : Type} [CommMonoid R] {s : ℕ} (F : Fin s → R)
    (hF : ∀ c, Irreducible (F c)) (hsq : Squarefree (∏ c, F c)) : Function.Injective F := by sorry
