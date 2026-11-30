-- Prove2me | Theorems.hex_a7.hex_dc.Thm_GlobalTheory_ConsCompare_cpOn_sub_quot
-- name    : GlobalTheory.ConsCompare.cpOn_sub_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:34:09.124135+00:00
-- url     : https://prove2.me/theorems/a7dcc763-f339-516f-8c39-168392fde544
-- title:
--   Cons Compare: cp On sub quot
-- statement:
--   The Cons Compare construction uses the cp On sub quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L346-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L346-L348

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
variable (a : A) {M M' : Type} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [FiniteDimensional k M] [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
  [FiniteDimensional k M']

theorem GlobalTheory.ConsCompare.cpOn_sub_quot (N : Submodule A M) : cpOn k a M = cpOn k a N * cpOn k a (M ⧸ N) := by sorry
