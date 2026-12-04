-- Prove2me | Theorems.hex_b4.hex_d1.Thm_GlobalTheory_AdelicU_SplitFrame_lamHat_eq
-- name    : GlobalTheory.AdelicU.SplitFrame.lamHat_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:27.791856+00:00
-- url     : https://prove2.me/theorems/b4d1943b-5f66-5722-8855-b953ffe4df11
-- title:
--   Split Frame: lam Hat eq
-- statement:
--   The Split Frame construction uses the lam Hat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemLatHatIffOfSupport.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemLatHatIffOfSupport.lean#L72-L74

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLatHatIffOfSupport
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

theorem GlobalTheory.AdelicU.SplitFrame.lamHat_eq (V : HSp D) :
    LamHat V = Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (frameLat V : Set (Fin V.rank → D.host.E)) := by sorry
