-- Prove2me | Theorems.hex_67.hex_f6.Thm_GlobalTheory_IwahoriTraceProof_iwahori_factorisation
-- name    : GlobalTheory.IwahoriTraceProof.iwahori_factorisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:07:15.243203+00:00
-- url     : https://prove2.me/theorems/67f623e2-e59d-5a77-994f-ed45469dae6d
-- title:
--   Iwahori Trace Proof: iwahori factorisation
-- statement:
--   The Iwahori Trace Proof construction uses the iwahori factorisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IwahoriTraceOfBorelCasselman.lean#L275-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IwahoriTraceOfBorelCasselman.lean#L275-L296

import Mathlib
import Definitions.hex_2d.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IwahoriDoubleCosets
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_43.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriangularOneAddMat
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open GlobalTheory GlobalTheory.IwahoriTraceProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n]

theorem GlobalTheory.IwahoriTraceProof.iwahori_factorisation {g : GL n k} (hg : g ∈ iwahori k n) :
    ∃ u ∈ unipO k n, ∃ d ∈ torusO k n, ∃ c ∈ unipLowerOne k n, g = u * diagT k n d * c := by sorry
