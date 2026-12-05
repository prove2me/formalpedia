-- Prove2me | Theorems.hex_55.hex_ad.Thm_GlobalTheory_CompanionTheory_GE_PSupp_restrict_map_app
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.restrict_map_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:57:56.97156+00:00
-- url     : https://prove2.me/theorems/55ad8fb5-d2c3-5b35-96cc-050478a770a3
-- title:
--   PSupp: restrict map app
-- statement:
--   The PSupp construction uses the restrict map app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuasicoherentOfSecsImage.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuasicoherentOfSecsImage.lean#L27-L31

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_e0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuasicoherentOfSecsImage
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict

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

theorem GlobalTheory.CompanionTheory.GE.PSupp.restrict_map_app {X : Scheme.{0}} (O : X.Opens) {Q P : X.Modules} (a : Q ⟶ P)
    (W : (O : Scheme.{0}).Opens) (y : Γ(Q.restrict O.ι, W)) :
    ((Scheme.Modules.restrictFunctor O.ι).map a).app W y =
      (P.restrictAppIso O.ι W).inv (a.app (O.ι ''ᵁ W) ((Q.restrictAppIso O.ι W).hom y)) := by sorry
