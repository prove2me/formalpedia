-- Prove2me | Theorems.hex_9e.hex_69.Thm_GlobalTheory_T_axLemma_finiteGalois_padic
-- name    : GlobalTheory.T.axLemma_finiteGalois_padic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:58.680938+00:00
-- url     : https://prove2.me/theorems/9e694ad2-d9d7-59e7-b87b-05701f2994d8
-- title:
--   T: ax Lemma finite Galois padic
-- statement:
--   The T construction uses the ax Lemma finite Galois padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AxLemmaFiniteGaloisPadicStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AxLemmaFiniteGaloisPadicStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaFiniteGaloisPadic
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_01.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaFiniteGaloisPadicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.axLemma_finiteGalois_padic : ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[l] L] [ValuativeExtension ℚ_[l] L] [FiniteDimensional ℚ_[l] L] [IsGalois ℚ_[l] L] [Algebra L (Om l)] [IsScalarTower ℚ_[l] L (Om l)], AxIn ℚ_[l] L l := by sorry
