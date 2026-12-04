-- Prove2me | Theorems.hex_96.hex_5c.Thm_GlobalTheory_ZetaSumU_exists_haar
-- name    : GlobalTheory.ZetaSumU.exists_haar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:48:35.494156+00:00
-- url     : https://prove2.me/theorems/965c28a4-f188-56e4-a0f7-23d420f5880e
-- title:
--   Zeta Sum U: exists haar
-- statement:
--   The Zeta Sum U construction uses the exists haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumUnramifiedZetaSumUnitaryInert.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumUnramifiedZetaSumUnitaryInert.lean#L67-L73

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_5a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingIntegralInertPlaceStatement
import Definitions.hex_16.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalDoublingSectionGraphDiagonalEqStatement
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightInvariantEqSumOpenSubgroupCosetsStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BiInvariantReplaceSameDoubleCosetSumsStatement
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SummableNormCosetOutStatement
import Definitions.hex_9a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitaryStatement
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumUnramifiedZetaSumUnitaryInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ZetaSumU
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {σ : L →+* L} {q n : ℕ}

theorem GlobalTheory.ZetaSumU.exists_haar (ϖ : L) (hU : IsUnramInv ϖ σ q) (n : ℕ) [MeasurableSpace (GU σ n)] [BorelSpace (GU σ n)] :
    ∃ μ : Measure (GU σ n), μ.IsHaarMeasure ∧ μ (KU σ n) = 1 := by sorry
