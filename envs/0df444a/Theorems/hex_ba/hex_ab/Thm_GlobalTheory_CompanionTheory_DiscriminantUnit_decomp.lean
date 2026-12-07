-- Prove2me | Theorems.hex_ba.hex_ab.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_decomp
-- name    : GlobalTheory.CompanionTheory.DiscriminantUnit.decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:59.087576+00:00
-- url     : https://prove2.me/theorems/baab715e-cc2e-56e4-bf0a-072e86281e14
-- title:
--   Discriminant Unit: decomp
-- statement:
--   The Discriminant Unit construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFour.lean#L11-L25

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscriminantUnit
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.DiscriminantUnit.decomp {S : Type*} [CommRing S] (σS : S →+* S) (hinv : ∀ a, σS (σS a) = a) {u t w : S}
    (hu : σS u = -u) (ht : σS t = t) (h2 : t * 2 = 1) (hw : w * u = 1) :
    IsUnit (u - σS u) ∧ ∀ a, ∃ x y, σS x = x ∧ σS y = y ∧ a = x + y * u := by sorry
