-- Prove2me | Theorems.hex_59.hex_1f.Thm_GlobalTheory_DblKFin_comm_of_at
-- name    : GlobalTheory.DblKFin.comm_of_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:53:35.106853+00:00
-- url     : https://prove2.me/theorems/591f4824-9782-5088-8f5a-3a690d7626db
-- title:
--   Dbl KFin: comm of at
-- statement:
--   The Dbl KFin construction uses the comm of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairGlobalIntegral.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairGlobalIntegral.lean#L23-L47

import Mathlib
import Definitions.hex_ca.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserArchFiniteDecompositionStatement
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingLatticeStatement
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingOrbitStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingMeasureStatement
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairStabiliserIntegralStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairGlobalIntegral
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblKFin

theorem GlobalTheory.DblKFin.comm_of_at {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {X : Spc F E n} (a f : UA σ X.J) (ha : a ∈ UAt σ X (evI F)) (hf : f ∈ UAt σ X (sndA F)) : a * f = f * a := by sorry
