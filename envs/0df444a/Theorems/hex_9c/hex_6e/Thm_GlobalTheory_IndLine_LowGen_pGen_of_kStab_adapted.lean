-- Prove2me | Theorems.hex_9c.hex_6e.Thm_GlobalTheory_IndLine_LowGen_pGen_of_kStab_adapted
-- name    : GlobalTheory.IndLine.LowGen.pGen_of_kStab_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:33:53.507044+00:00
-- url     : https://prove2.me/theorems/9c6e6d09-04e4-50df-99b7-ebdb17fc6f20
-- title:
--   Low Gen: p Gen of k Stab adapted
-- statement:
--   The Low Gen construction uses the p Gen of k Stab adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAMatchedDescent.lean#L29-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAMatchedDescent.lean#L29-L130

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_18.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaUnfolding
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_61.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotentStatement
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilLineCommutatorActionStatement
import Definitions.hex_ba.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCompactLineActionStatement
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_08.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescent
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.LowGen
open GlobalTheory.IndLine.PGenReal
open GlobalTheory.ThK.RealUniq

theorem GlobalTheory.IndLine.LowGen.pGen_of_kStab_adapted (hKP : GlobalTheory.ThK.KP) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {B : Base F E} {a a' d₁ i₀ i₁ : ℕ} {G : Geo σ a a'} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁}
    (hH' : H'.IsAdapted σ B G.W W₁ i₀ i₁) {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F a a'}
    {Rf : FinMaps F a a'} (hM : IsMatched B G X om om' R Rf) (V : Submodule ℂ R.Pi) (hV : V ≠ ⊥)
    (hKV : KStab B G.M om R.p V) : PGen B G.M om R.p W₁ H' V := by sorry
