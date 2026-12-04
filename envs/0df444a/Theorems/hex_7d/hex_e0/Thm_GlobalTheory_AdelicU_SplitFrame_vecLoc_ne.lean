-- Prove2me | Theorems.hex_7d.hex_e0.Thm_GlobalTheory_AdelicU_SplitFrame_vecLoc_ne
-- name    : GlobalTheory.AdelicU.SplitFrame.vecLoc_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:49:47.100252+00:00
-- url     : https://prove2.me/theorems/7de0401b-4009-57af-88b1-785dfb4088ec
-- title:
--   Split Frame: vec Loc ne
-- statement:
--   The Split Frame construction uses the vec Loc ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemLatHatIffOfSupport.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemLatHatIffOfSupport.lean#L67-L70

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLatHatIffOfSupport
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField GlobalTheory.SplitHecke
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SplitFrame
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}

theorem GlobalTheory.AdelicU.SplitFrame.vecLoc_ne (he : IsSplitIdem D e) (hπ : Chart e v π) {n : ℕ} (y : Fin n → AE D)
    (u : HeightOneSpectrum (𝓞 D.host.F)) (hu : u ≠ v) : vecLoc u (fun i => finPart D (e * y i)) = 0 := by sorry
