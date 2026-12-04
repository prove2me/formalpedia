-- Prove2me | Theorems.hex_52.hex_0a.Thm_GlobalTheory_StdFrames_exists_frame_ortho
-- name    : GlobalTheory.StdFrames.exists_frame_ortho
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:02:49.829616+00:00
-- url     : https://prove2.me/theorems/520a1461-895f-591b-9ccb-a211c7eb2c35
-- title:
--   Std Frames: exists frame ortho
-- statement:
--   The Std Frames construction uses the exists frame ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L320-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L320-L358

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.StdFrames.exists_frame_ortho (V : HSp D) (b : Bool)
    (h : Formalism.HermitianLatticesTheory.IsOrthoLattice (if b then -V.hT else V.hT) V.L0 V.rank) :
    ∃ β, IsSDFrame V β (crdLat V V.L0) 1 ∧ (∃ B : Matrix (Fin V.rank) (Fin V.rank) D.host.E, β.val = ratM B ∧
      Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) B * V.gram * B = if b then -1 else 1) ∧
      (IsStdSpace V → β = 1) := by sorry
