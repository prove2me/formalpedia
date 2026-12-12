-- Prove2me | Theorems.hex_64.hex_c7.Thm_GlobalTheory_FrameOf_g_fin
-- name    : GlobalTheory.FrameOf.g_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:29:06.192306+00:00
-- url     : https://prove2.me/theorems/64c720a5-72ad-5b95-a079-5339f0acc957
-- title:
--   Frame Of: g fin
-- statement:
--   The Frame Of construction uses the g fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameStatement.lean#L125-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameStatement.lean#L125-L144

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleEmbeddingExtensionStatement
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleClassesRationalLiftFormsLevelStatement
import Definitions.hex_50.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAtSmallPlaceStatement
import Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaAtSmallPlaceStatement
import Definitions.hex_56.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlaceStatement
import Definitions.hex_d5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameAtSmallPlaceStatement
import Definitions.hex_06.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermutationAtSmallPlaceStatement
import Definitions.hex_44.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutationAtSmallPlaceStatement
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsAtSmallPlaceStatement
import Definitions.hex_f5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a2.hex_69.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fin
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie
open Formalism.CohomologicalDescent.LogSmallConstantBounds (Par)
open Formalism.CohomologicalDescent.ShortWeightBounds (Wts)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameOf

theorem GlobalTheory.FrameOf.g_fin : ∀ (K : Type) [Field K] [NumberField K] (l : ℕ) [Fact l.Prime] (e0 : K →+* PadicAlgCl l) (M : ℕ), 0 < M →
    FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range e0 ∪ {z : PadicAlgCl l | z ^ M = 1})) := by sorry
