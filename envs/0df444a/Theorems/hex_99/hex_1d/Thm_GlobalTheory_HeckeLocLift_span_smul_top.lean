-- Prove2me | Theorems.hex_99.hex_1d.Thm_GlobalTheory_HeckeLocLift_span_smul_top
-- name    : GlobalTheory.HeckeLocLift.span_smul_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:05:03.312763+00:00
-- url     : https://prove2.me/theorems/991de10f-bf17-5b70-946d-239079465005
-- title:
--   Hecke Loc Lift: span smul top
-- statement:
--   The Hecke Loc Lift construction uses the span smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeElementIdempotentPartSplitPlaceLattic.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeElementIdempotentPartSplitPlaceLattic.lean#L18-L30

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_77.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalMatrixChartSplitIdempotentCompletionStatement
import Definitions.hex_a0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentPartCompletedLatticeLocalChartStatement
import Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLatticeStatement
import Definitions.hex_26.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeElementIdempotentPartSplitPlaceLattic
import Theorems.hex_26.hex_20.Thm_GlobalTheory_HeckeLocMatrix_span_smul_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.HeckeLocLift
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix

theorem GlobalTheory.HeckeLocLift.span_smul_top {D : D7} {n : ℕ} (P : Formalism.L2.DIV.Pl D.host.E) (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E))
    (hL : Submodule.span D.host.E (L : Set (Fin n → D.host.E)) = ⊤) :
    Submodule.span D.host.E ((P.asIdeal • L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) : Set (Fin n → D.host.E)) = ⊤ := by sorry
