-- Prove2me | Theorems.hex_d5.hex_74.Thm_GlobalTheory_ThKOrthCusp_polData_of_polMatch
-- name    : GlobalTheory.ThKOrthCusp.polData_of_polMatch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:56:58.041838+00:00
-- url     : https://prove2.me/theorems/d57425bd-b96e-53a0-94fd-ae557c5a902c
-- title:
--   Th KOrth Cusp: pol Data of pol Match
-- statement:
--   The Th KOrth Cusp construction uses the pol Data of pol Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftNonvanishing.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftNonvanishing.lean#L32-L39

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_bb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalScaleHermitianFormStatement
import Definitions.hex_89.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolDataPairStatement
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataWittFrameScaledStatement
import Definitions.hex_ca.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoWittFrameStatement
import Definitions.hex_e6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermNonzeroVectorStatement
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIsotropicVectorsStatement
import Definitions.hex_d7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicColumnsExtendWittStatement
import Definitions.hex_c3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAlongSubsetStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicLinearCombinationConstStatement
import Definitions.hex_5b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicSubScalarMulStatement
import Definitions.hex_7d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThKOrthCusp

theorem GlobalTheory.ThKOrthCusp.polData_of_polMatch {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'} {Φ Φ'}
    (h : PolMatch B G X R Rf Φ Φ') : Φ ∈ GlobalTheory.ThK.PolData B G.M ∧ Φ' ∈ GlobalTheory.ThK.PolData B G.M' := by sorry
