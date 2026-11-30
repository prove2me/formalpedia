-- Prove2me | Theorems.hex_90.hex_ac.Thm_GlobalTheory_KerJ_RhoThree_emb_ne
-- name    : GlobalTheory.KerJ.RhoThree.emb_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:17:18.101075+00:00
-- url     : https://prove2.me/theorems/90accc2b-e500-5843-aa55-c3bf23cbc663
-- title:
--   Rho Three: emb ne
-- statement:
--   The Rho Three construction uses the emb ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RhoThreeOfOfDeterminantCharacterFiniteOrderType.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RhoThreeOfOfDeterminantCharacterFiniteOrderType.lean#L79-L84

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_41.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoThreeOfOfDeterminantCharacterFiniteOrderType
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.RhoThree
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.Host GlobalTheory.KerJ NumberField Classical

theorem GlobalTheory.KerJ.RhoThree.emb_ne (D : D7) (τ : D.what₂.Tau) (z : letI := D.host.cmStar; unitary D.host.E) :
    embT D τ (z : D.host.E) ≠ 0 := by sorry
