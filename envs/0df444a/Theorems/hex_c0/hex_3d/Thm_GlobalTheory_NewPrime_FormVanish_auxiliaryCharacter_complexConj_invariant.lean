-- Prove2me | Theorems.hex_c0.hex_3d.Thm_GlobalTheory_NewPrime_FormVanish_auxiliaryCharacter_complexConj_invariant
-- name    : GlobalTheory.NewPrime.FormVanish.auxiliaryCharacter_complexConj_invariant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:57:30.519799+00:00
-- url     : https://prove2.me/theorems/c03d3759-60b1-577d-af52-02a7bee08955
-- title:
--   Form Vanish: auxiliary Character complex Conj invariant
-- statement:
--   The Form Vanish construction uses the auxiliary Character complex Conj invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwoMulCocycleValuesZeroOnSmallSubgroup.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwoMulCocycleValuesZeroOnSmallSubgroup.lean#L38-L47

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_e9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTopOfResidue
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_47.hex_29.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_PolarTraceMulVecMulVecEq
import Definitions.hex_e6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroup
import Definitions.hex_f3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoMulCocycleValuesZeroOnSmallSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open Matrix
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.FormVanish

theorem GlobalTheory.NewPrime.FormVanish.auxiliaryCharacter_complexConj_invariant {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw)
    (g : GE N) : eps0 X i (cConj X g) = eps0 X i g := by sorry
