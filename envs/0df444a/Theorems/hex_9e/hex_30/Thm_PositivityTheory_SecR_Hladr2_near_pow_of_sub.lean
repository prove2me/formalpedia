-- Prove2me | Theorems.hex_9e.hex_30.Thm_PositivityTheory_SecR_Hladr2_near_pow_of_sub
-- name    : PositivityTheory.SecR.Hladr2.near_pow_of_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:13.270491+00:00
-- url     : https://prove2.me/theorems/9e305534-cc02-5f09-8c5f-3caddc14e519
-- title:
--   Hladr2: near pow of sub
-- statement:
--   The Hladr2 construction uses the near pow of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HeckeCharacterDeRham/DeRhamHeckeResults/LAdicHeckeDeRham/LAdicHeckeFields/FieldOfLeaves.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HeckeCharacterDeRham/DeRhamHeckeResults/LAdicHeckeDeRham/LAdicHeckeFields/FieldOfLeaves.lean#L79-L85

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_60.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateLimitCongruenceStatement
import Definitions.hex_a0.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTendsStatement
import Definitions.hex_2d.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinearStatement
import Definitions.hex_ac.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUniqueStatement
import Definitions.hex_51.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateEventuallyZeroStatement
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTorsionApproximationStatement
import Definitions.hex_35.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateLimitKernelZeroStatement
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
import Definitions.hex_24.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNearPowerExistsStatement
import Definitions.hex_df.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesDeRhamPeriodStatement
import Definitions.hex_dc.hex_ce.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_Reduce
import Definitions.hex_d5.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateNormCyclotomicStatement
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateEndomorphismSeriesExistsStatement
import Definitions.hex_3e.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegralStatement
import Definitions.hex_14.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidueStatement
import Definitions.hex_a3.hex_e5.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_FieldOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open PositivityTheory PositivityTheory.SecR PositivityTheory.SecR.Hladr2
variable {l : ℕ} [Fact l.Prime]

theorem PositivityTheory.SecR.Hladr2.near_pow_of_sub {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {a b : B} (ha : a ∈ S) (hb : b ∈ S)
    (h : ∃ s ∈ S, a - b = ϖ * s) (M : ℕ) : ∃ s ∈ S, a ^ M - b ^ M = ϖ * s := by sorry
