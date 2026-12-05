-- Prove2me | Theorems.hex_ab.hex_7a.Thm_GlobalTheory_CompanionTheory_GE_SupSecs_sup_eq_imageSubobject
-- name    : GlobalTheory.CompanionTheory.GE.SupSecs.sup_eq_imageSubobject
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:46:48.227241+00:00
-- url     : https://prove2.me/theorems/ab7a4ac1-cd68-5493-bdaa-b28c2d97ca51
-- title:
--   Sup Secs: sup eq image Subobject
-- statement:
--   The Sup Secs construction uses the sup eq image Subobject property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuasicoherentSupSections.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuasicoherentSupSections.lean#L18-L28

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.SupSecs
variable {X : Scheme.{0}} {E : X.Modules}

theorem GlobalTheory.CompanionTheory.GE.SupSecs.sup_eq_imageSubobject (S T : Subobject E) : S ⊔ T = imageSubobject (sumMap S T) := by sorry
