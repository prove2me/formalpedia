-- Prove2me | Theorems.hex_74.hex_cc.Thm_P2M_GlobalTheory_PMon_BdRTied___injective_b075c737ed15
-- name    : P2M_GlobalTheory_PMon_BdRTied___injective_b075c737ed15
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:46.233172+00:00
-- url     : https://prove2.me/theorems/74cc0427-13c3-5ad5-8692-2895fbd84c65
-- title:
--   P2 M Global Theory PMon Bd RTied   injective b075c737ed15: P2 M Global Theory PMon Bd RTied   injective b075c737ed15
-- statement:
--   The P2 M Global Theory PMon Bd RTied   injective b075c737ed15 construction uses the P2 M Global Theory PMon Bd RTied   injective b075c737ed15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPeriodRingFieldTPowFiltrationUnits.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPeriodRingFieldTPowFiltrationUnits.lean#L28-L29

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.BdRTied
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem P2M_GlobalTheory_PMon_BdRTied___injective_b075c737ed15 : Function.Injective P.ιB := by sorry

alias «GlobalTheory».«PMon».«BdRTied».«ι_injective» := P2M_GlobalTheory_PMon_BdRTied___injective_b075c737ed15
