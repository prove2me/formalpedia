-- Prove2me | Theorems.hex_c7.hex_e1.Thm_GlobalTheory_EquivConst_phiAt_apply
-- name    : GlobalTheory.EquivConst.phiAt_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:09:07.714517+00:00
-- url     : https://prove2.me/theorems/c7e1b847-3c00-56b1-b494-ac832641c9c8
-- title:
--   Equiv Const: phi At apply
-- statement:
--   The Equiv Const construction uses the phi At apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantUnitConstantsGoodEmbedding.lean#L145-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantUnitConstantsGoodEmbedding.lean#L145-L148

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_77.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMemCuspFormsOfActionLawsStatement
import Definitions.hex_d3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelActionCuspFormRepresentationStatement
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteGroupRightActionComponentsStatement
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCocycleCoboundaryOfTrivialOnStabilisers
import Definitions.hex_45.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidualCharacterDetValuesMemCoeffFieldStatement
import Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConstStatement
import Definitions.hex_55.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveStabiliserCharacterDetStatement
import Definitions.hex_af.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantUnitConstantsGoodEmbedding
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EquivConst

theorem GlobalTheory.EquivConst.phiAt_apply {D : D7} (T : CoreJ D) (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ) (hV : T.V ((i : ℕ) + 1) σ = Wc D i)
    (c : (T.U ((i : ℕ) + 1) σ).Comp → ℂ) (f : T.R ((i : ℕ) + 1)) (h : GA D (Wc D i)) :
    phiAt T i σ hV c f h = c (castDict hV (T.dict ((i : ℕ) + 1) σ) h).1 * castDict hV (T.mu ((i : ℕ) + 1) σ) h *
      rdU (T.U ((i : ℕ) + 1) σ) f (castDict hV (T.dict ((i : ℕ) + 1) σ) h).1 (castDict hV (T.dict ((i : ℕ) + 1) σ) h).2 := by sorry
