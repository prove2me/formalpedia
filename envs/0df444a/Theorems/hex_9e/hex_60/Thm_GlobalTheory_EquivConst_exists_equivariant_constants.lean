-- Prove2me | Theorems.hex_9e.hex_60.Thm_GlobalTheory_EquivConst_exists_equivariant_constants
-- name    : GlobalTheory.EquivConst.exists_equivariant_constants
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:07:36.343894+00:00
-- url     : https://prove2.me/theorems/9e607291-4e40-5570-9270-3f753516103b
-- title:
--   Equiv Const: exists equivariant constants
-- statement:
--   The Equiv Const construction uses the exists equivariant constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantUnitConstantsGoodEmbedding.lean#L152-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantUnitConstantsGoodEmbedding.lean#L152-L202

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.EquivConst.exists_equivariant_constants : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)), R.toLevCh.Is A.μ0 → TieIn T R κ v₀ → T.pb = R.C.P.pb → (∀ i, OMPins T R κ v₀ O i) → ∀ (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ), GoodEmb T.Q.c σ → ∀ hV : T.V ((i : ℕ) + 1) σ = Wc D i, ∃ c', CUnit c' ∧ EqAt T R κ (O i) σ hV c' := by sorry
