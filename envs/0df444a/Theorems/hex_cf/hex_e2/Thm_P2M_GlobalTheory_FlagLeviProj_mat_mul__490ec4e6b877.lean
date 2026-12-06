-- Prove2me | Theorems.hex_cf.hex_e2.Thm_P2M_GlobalTheory_FlagLeviProj_mat_mul__490ec4e6b877
-- name    : P2M_GlobalTheory_FlagLeviProj_mat_mul__490ec4e6b877
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:54:24.487524+00:00
-- url     : https://prove2.me/theorems/cfe273c6-b9bb-5922-b0d4-825851fba00a
-- title:
--   P2 M Global Theory Flag Levi Proj mat mul  490ec4e6b877: P2 M Global Theory Flag Levi Proj mat mul  490ec4e6b877
-- statement:
--   The P2 M Global Theory Flag Levi Proj mat mul  490ec4e6b877 construction uses the P2 M Global Theory Flag Levi Proj mat mul  490ec4e6b877 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviDecomposition.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviDecomposition.lean#L58-L58

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneUnipotentDecompositionStatement
import Definitions.hex_ed.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.FlagLeviProj
open GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_FlagLeviProj_mat_mul__490ec4e6b877 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a b : UA σ J) : mat (a * b) = mat a * mat b := by sorry

alias «GlobalTheory».«FlagLeviProj».«mat_mul'» := P2M_GlobalTheory_FlagLeviProj_mat_mul__490ec4e6b877
