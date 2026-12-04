-- Prove2me | Theorems.hex_c4.hex_60.Thm_GlobalTheory_HeightUnique_linSubst_C_mul
-- name    : GlobalTheory.HeightUnique.linSubst_C_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:25:36.044294+00:00
-- url     : https://prove2.me/theorems/c460cb60-0a7d-541a-b614-6d2ed47066dc
-- title:
--   Height Unique: lin Subst C mul
-- statement:
--   The Height Unique construction uses the lin Subst C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinSubstLinSubst.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinSubstLinSubst.lean#L56-L59

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.ChowHt GlobalTheory.Adelic MvPolynomial ReciprocityTheory.MultiplicativeHeights
open GlobalTheory GlobalTheory.HeightUnique
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
set_option autoImplicit false

theorem GlobalTheory.HeightUnique.linSubst_C_mul {R : Type} [CommRing R] {B N n : ℕ} (M : Matrix (Fin N) (Fin n) R) (c : R)
    (f : MvPolynomial (Fin B × Fin N) R) :
    _root_.GlobalTheory.ChowHt.linSubst M (C c * f) = C c * _root_.GlobalTheory.ChowHt.linSubst M f := by sorry
