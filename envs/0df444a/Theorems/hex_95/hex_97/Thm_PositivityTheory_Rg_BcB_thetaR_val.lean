-- Prove2me | Theorems.hex_95.hex_97.Thm_PositivityTheory_Rg_BcB_thetaR_val
-- name    : PositivityTheory.Rg.BcB.thetaR_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:56:42.121053+00:00
-- url     : https://prove2.me/theorems/95973de6-7a1e-43e0-a6ca-648cee17c9f5
-- title:
--   Bc B: theta R val
-- statement:
--   The Bc B construction uses the theta R val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IsotropicMahlerBounds/VeryCuspZero.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IsotropicMahlerBounds/VeryCuspZero.lean#L22-L23

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB

theorem PositivityTheory.Rg.BcB.thetaR_val {A : Type} [CommRing A] (σ : A →+* A) (n : ℕ) (g : GL (Fin n) A) :
    (thetaR σ n g).val = (((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A).map σ)ᵀ := by sorry
