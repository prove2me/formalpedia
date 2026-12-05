-- Prove2me | Theorems.hex_c6.hex_a0.Thm_GlobalTheory_CompanionTheory_GE_PSupp_secs_mk
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.secs_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:57:42.693479+00:00
-- url     : https://prove2.me/theorems/c6a03795-cf0d-5836-b1e0-263e19ea16eb
-- title:
--   PSupp: secs mk
-- statement:
--   The PSupp construction uses the secs mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuasicoherentOfSecsImage.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuasicoherentOfSecsImage.lean#L15-L25

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_e0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuasicoherentOfSecsImage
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp

theorem GlobalTheory.CompanionTheory.GE.PSupp.secs_mk {X : Scheme.{0}} {E F : X.Modules} (i : F ⟶ E) [Mono i] (V : X.Opens) :
    secs (Subobject.mk i) V = Set.range (i.app V) := by sorry
