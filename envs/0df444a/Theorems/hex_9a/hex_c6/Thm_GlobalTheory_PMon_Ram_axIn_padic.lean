-- Prove2me | Theorems.hex_9a.hex_c6.Thm_GlobalTheory_PMon_Ram_axIn_padic
-- name    : GlobalTheory.PMon.Ram.axIn_padic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:36:48.765785+00:00
-- url     : https://prove2.me/theorems/9ac67f49-dda0-5c4b-ac6e-85dcdf1eea83
-- title:
--   Ram: ax In padic
-- statement:
--   The Ram construction uses the ax In padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AxLemmaFiniteGaloisPadic.lean#L24-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AxLemmaFiniteGaloisPadic.lean#L24-L59

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldIntegerIffAlgebraicClosureNormStatement
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaFiniteGaloisPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.axIn_padic : ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra ℚ_[l] L] [ValuativeExtension ℚ_[l] L] [FiniteDimensional ℚ_[l] L]
    [IsGalois ℚ_[l] L] [Algebra L (Om l)] [IsScalarTower ℚ_[l] L (Om l)], AxIn ℚ_[l] L l := by sorry
