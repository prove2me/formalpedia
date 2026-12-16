-- Prove2me | Theorems.hex_83.hex_c5.Thm_GlobalTheory_IndLine_frobInf_offEig
-- name    : GlobalTheory.IndLine.frobInf_offEig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:47:32.793626+00:00
-- url     : https://prove2.me/theorems/83c549e4-a400-582d-a1b2-99791d422281
-- title:
--   Ind Line: frob Inf off Eig
-- statement:
--   The Ind Line construction uses the frob Inf off Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAInductionThetaLift.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAInductionThetaLift.lean#L30-L53

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_44.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaUnramifiedStatement
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaGlobalFactorStatement
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaVanishingStatement
import Definitions.hex_43.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAInductionThetaLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IndLine

theorem GlobalTheory.IndLine.frobInf_offEig {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {b a' : ℕ} {G : Geo σ (b + 2) a'} {G₁ : Geo σ b a'} {H' : Plane E (b + 2 + a') (b + a')}
    {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F (b + 2) a'} {Rf : FinMaps F (b + 2) a'}
    {om₁ : Rep σ G₁.V G₁.W} {om₁' : Rep σ G₁.V' G₁.W} {R₁ : RealMaps F b a'} {Rf₁ : FinMaps F b a'}
    (hM : IsMatched B G X om om' R Rf) (hM₁ : IsMatched B G₁ X om₁ om₁' R₁ Rf₁) {φ : R.Pi →ₗ[ℂ] R₁.Pi}
    (hφ : IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2) φ) {x : R.Pi}
    (hx : IsOffEig B G.M om R.p G₁.W H' X.α ((a' : ℝ) / 2) x) : φ x = 0 := by sorry
