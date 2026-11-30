-- Prove2me | Theorems.hex_66.hex_b2.Thm_GlobalTheory_UnitResidue_exists_unit_mod
-- name    : GlobalTheory.UnitResidue.exists_unit_mod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:36.987583+00:00
-- url     : https://prove2.me/theorems/66b2dbf2-3cc3-57e3-b7b5-b2b6e55a8218
-- title:
--   Unit Residue: exists unit mod
-- statement:
--   The Unit Residue construction uses the exists unit mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L33-L60

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitResidue

theorem GlobalTheory.UnitResidue.exists_unit_mod {O : Type} [CommRing O] (I J : Ideal O) (hIJ : I ⊔ J = ⊤) (N : O) (hI : N ∈ I) (hJ : N ∈ J)
    [Finite (O ⧸ Ideal.span {N})] (u : O) (hu : IsUnit (Ideal.Quotient.mk I u)) :
    ∃ b b' k : O, b * b' = 1 + N * k ∧ b - u ∈ I ∧ b - 1 ∈ J := by sorry
