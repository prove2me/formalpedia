-- Prove2me | Theorems.hex_b7.hex_bc.Thm_GlobalTheory_DefU_continuous_pInfComp
-- name    : GlobalTheory.DefU.continuous_pInfComp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:07.481803+00:00
-- url     : https://prove2.me/theorems/b7bc1851-c42e-599d-97b2-9f476e55cbfa
-- title:
--   Def U: continuous p Inf Comp
-- statement:
--   The Def U construction uses the continuous p Inf Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousRetractionOntoUnitaryArchimedean.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousRetractionOntoUnitaryArchimedean.lean#L73-L77

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.DefU.continuous_pInfComp : Continuous (pInf E) := by sorry
