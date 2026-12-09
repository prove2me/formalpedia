-- Prove2me | Theorems.hex_9a.hex_4b.Thm_GlobalTheory_EquivConst_exists_unit_constants
-- name    : GlobalTheory.EquivConst.exists_unit_constants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:12:17.908418+00:00
-- url     : https://prove2.me/theorems/9a4b47ac-3a3e-5b39-ad3f-e31cf98780e7
-- title:
--   Equiv Const: exists unit constants
-- statement:
--   The Equiv Const construction uses the exists unit constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantUnitConstantsGoodEmbedding.lean#L20-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantUnitConstantsGoodEmbedding.lean#L20-L118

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
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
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

theorem GlobalTheory.EquivConst.exists_unit_constants {X G H C : Type} [Group G] [Finite G] [Group H] (L : G → H → Prop) (cp : H → X)
    (ρ : G → C → C) (r : C → H → ℂ) (mu : H → ℂ) (s : G → ℂ) (mv : X → G → X) (z : X → G → ℂ)
    (hex : ∀ g, ∃ k, L g k) (hL : ∀ g g' k k', L g k → L g' k' → L (g * g') (k * k'))
    (hρ1 : ∀ f, ρ 1 f = f) (hρ : ∀ g g' f, ρ (g * g') f = ρ g (ρ g' f))
    (hmu : ∀ h k, mu (h * k) = mu h * mu k) (hmu1 : ∀ h, ‖mu h‖ = 1)
    (hs1 : s 1 = 1) (hs : ∀ g g', s (g * g') = s g * s g')
    (hmv1 : ∀ x, mv x 1 = x) (hmv : ∀ x g g', mv x (g * g') = mv (mv x g) g')
    (hcp : ∀ g k, L g k → ∀ h, cp (h * k) = mv (cp h) g)
    (hz1 : ∀ x g, ‖z x g‖ = 1) (hz : ∀ g k, L g k → ∀ f h, r (ρ g f) h = z (cp h) g * r f (h * k))
    (hst : ∀ g k, L g k → ∀ h, cp (h * k) = cp h → ∀ f, mu h * r (ρ g f) h = s g * (mu (h * k) * r f (h * k))) :
    ∃ c : X → ℂ, (∀ x, ‖c x‖ = 1) ∧ ∀ g k, L g k → ∀ f h,
      c (cp h) * mu h * r (ρ g f) h = s g * (c (cp (h * k)) * mu (h * k) * r f (h * k)) := by sorry
