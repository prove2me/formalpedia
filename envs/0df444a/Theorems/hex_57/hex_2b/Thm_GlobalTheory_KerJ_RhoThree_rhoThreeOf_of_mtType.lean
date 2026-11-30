-- Prove2me | Theorems.hex_57.hex_2b.Thm_GlobalTheory_KerJ_RhoThree_rhoThreeOf_of_mtType
-- name    : GlobalTheory.KerJ.RhoThree.rhoThreeOf_of_mtType
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:17:32.932241+00:00
-- url     : https://prove2.me/theorems/572b7f2d-72e0-593f-b023-7ff68a6b97f9
-- title:
--   Rho Three: rho Three Of of mt Type
-- statement:
--   The Rho Three construction uses the rho Three Of of mt Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RhoThreeOfOfDeterminantCharacterFiniteOrderType.lean#L86-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RhoThreeOfOfDeterminantCharacterFiniteOrderType.lean#L86-L132

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_41.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoThreeOfOfDeterminantCharacterFiniteOrderType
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

theorem GlobalTheory.KerJ.RhoThree.rhoThreeOf_of_mtType : ∀ (D : D7) (u : D.what₂.Word) (C : ColumnChain D.R D.what₂.Tau (D.hcW u)) (mt : ℕ → D.Dt →* ℂˣ),
    MtType u mt → rhoThreeOf D C mt := by sorry
