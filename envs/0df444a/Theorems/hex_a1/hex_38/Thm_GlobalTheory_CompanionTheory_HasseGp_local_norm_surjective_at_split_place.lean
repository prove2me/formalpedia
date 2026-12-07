-- Prove2me | Theorems.hex_a1.hex_38.Thm_GlobalTheory_CompanionTheory_HasseGp_local_norm_surjective_at_split_place
-- name    : GlobalTheory.CompanionTheory.HasseGp.local_norm_surjective_at_split_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:35.449829+00:00
-- url     : https://prove2.me/theorems/a1388992-22b6-56a0-9562-6b4bd0a0783b
-- title:
--   Hasse Gp: local norm surjective at split place
-- statement:
--   The Hasse Gp construction uses the local norm surjective at split place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasseNormGroupProperty.lean#L113-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasseNormGroupProperty.lean#L113-L135

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HasseGp
open GlobalTheory.QuadSymbol Matrix
open GroundTheory.Automorphic.Reduction (finEval infEval)
open GroundTheory.Global.AdicLiesOver
open AdeleBaseChange SemiLocal
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.HasseGp.local_norm_surjective_at_split_place {F : Type} [Field F] [NumberField F] [Algebra F K] (h2 : Module.finrank F K = 2)
    (v : HeightOneSpectrum (𝓞 F)) (w₁ w₂ : SemiLocal.PlacesOver K v) (hne : w₁ ≠ w₂)
    (x : (v.adicCompletion F)ˣ) : x ∈ (IdeleNorm.finiteLocalNorm K v).range := by sorry
