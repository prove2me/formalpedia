-- Prove2me | Theorems.hex_5e.hex_98.Thm_GlobalTheory_DefU_LocRet_commute_ret
-- name    : GlobalTheory.DefU.LocRet.commute_ret
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:06:53.475689+00:00
-- url     : https://prove2.me/theorems/5e9886ae-852b-509c-9bcf-10ce37b93622
-- title:
--   Loc Ret: commute ret
-- statement:
--   The Loc Ret construction uses the commute ret property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousRetractionOntoUnitaryLocalPoints.lean#L163-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousRetractionOntoUnitaryLocalPoints.lean#L163-L173

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.LocRet
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E))
variable {w} {n : ℕ}

theorem GlobalTheory.DefU.LocRet.commute_ret (g : UA E n) (y : locU n w) : Commute ((ret w n g : UA E n)⁻¹ * g) (y : UA E n) := by sorry
