-- Prove2me | Theorems.hex_8d.hex_4b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_CovolA_cvN_ratTup
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.CovolA.cvN_ratTup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:23:08.953091+00:00
-- url     : https://prove2.me/theorems/8d4bbb6c-2013-5571-9282-a17654cb2073
-- title:
--   Covol A: cv N rat Tup
-- statement:
--   The Covol A construction uses the cv N rat Tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovolumeOneEulerProductMeasureExists.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovolumeOneEulerProductMeasureExists.lean#L16-L21

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_38.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecomposition
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_15.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneEulerProductMeasureExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.CovolA
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB
open GlobalTheory.CompanionTheory.SiegelND.DxN GlobalTheory.CompanionTheory.Hypotheses₂.OneV.DxEuler
open scoped TensorProduct ENNReal NNReal

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.CovolA.cvN_ratTup {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    {d M n : ℕ} (b : Module.Basis (Fin d) F E) (r : Fin n → Fin M → E) (p : Fin n × (Fin M × Fin d)) :
    cvN R b (ratTup R r : Fin n → Fin M → R ⊗[F] E) p = algebraMap F R (b.repr (r p.1 p.2.1) p.2.2) := by sorry
