-- Prove2me | Theorems.hex_9f.hex_80.Thm_GlobalTheory_SmallFInF_isCompact_ballM
-- name    : GlobalTheory.SmallFInF.isCompact_ballM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:29:53.663258+00:00
-- url     : https://prove2.me/theorems/9f8091c4-d77d-50e2-b181-fb058520c311
-- title:
--   Small FIn F: is Compact ball M
-- statement:
--   The Small FIn F construction uses the is Compact ball M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlOrbitIntegralDepthDatumMemSubfield.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlOrbitIntegralDepthDatumMemSubfield.lean#L39-L56

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFlatIntegrand
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_66.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRamifiedCharDetSingularMatrixCosetEqZeroStatement
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharInvertibleMatrixBallMemSubfieldStatement
import Definitions.hex_ce.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeDepthCompFrameBlockBoundedPeriodicStatement
import Definitions.hex_31.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlOrbitIntegralDepthDatumMemSubfield
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open ValuativeRel Formalism.L2.Host
open GlobalTheory GlobalTheory.SmallFInF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmallFInF.isCompact_ballM {n : Type} [Fintype n] (R : kˣ) :
    IsCompact {y : Matrix n n k | ∀ i j, valuation k (y i j) ≤ valuation k (R : k)} := by sorry
