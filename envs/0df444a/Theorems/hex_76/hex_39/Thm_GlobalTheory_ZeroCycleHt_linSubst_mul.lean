-- Prove2me | Theorems.hex_76.hex_39.Thm_GlobalTheory_ZeroCycleHt_linSubst_mul
-- name    : GlobalTheory.ZeroCycleHt.linSubst_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:56:32.080376+00:00
-- url     : https://prove2.me/theorems/763913ab-ea27-5b1b-b93d-a8952de22095
-- title:
--   Zero Cycle Ht: lin Subst mul
-- statement:
--   The Zero Cycle Ht construction uses the lin Subst mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMultiHomogeneousProd.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMultiHomogeneousProd.lean#L18-L20

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsEqISup
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open GlobalTheory.IndefiniteRowSideFullHecke.FramedLatticeZeroCycleHeight
open GlobalTheory GlobalTheory.ZeroCycleHt

theorem GlobalTheory.ZeroCycleHt.linSubst_mul {R : Type} [CommRing R] {B N n : ℕ} (M : Matrix (Fin N) (Fin n) R)
    (f g : MvPolynomial (Fin B × Fin N) R) : linSubst M (f * g) = linSubst M f * linSubst M g := by sorry
