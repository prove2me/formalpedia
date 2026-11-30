-- Prove2me | Theorems.hex_a6.hex_c1.Thm_GlobalTheory_DualPairCompare_gen_parts
-- name    : GlobalTheory.DualPairCompare.gen_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:55:46.185751+00:00
-- url     : https://prove2.me/theorems/a6c1dd04-e23a-5b7e-b26f-81cdcea21575
-- title:
--   Dual Pair Compare: gen parts
-- statement:
--   The Dual Pair Compare construction uses the gen parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EmbeddingXiZeroNeZero.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EmbeddingXiZeroNeZero.lean#L36-L50

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.DualPairCompare.gen_parts (R S : Type) [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] (z : (R × S) ⊗[F] E)
    (h1 : Algebra.TensorProduct.map (AlgHom.fst F R S) (AlgHom.id F E) z = 0)
    (h2 : Algebra.TensorProduct.map (AlgHom.snd F R S) (AlgHom.id F E) z = 0) : z = 0 := by sorry
