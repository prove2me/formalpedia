-- Prove2me | Theorems.hex_b3.hex_e3.Thm_GlobalTheory_UnitaryBC_UA_ext_cEmb
-- name    : GlobalTheory.UnitaryBC.UA_ext_cEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:55.181492+00:00
-- url     : https://prove2.me/theorems/b3e35227-20c5-5f81-a183-99e1fe4e02fe
-- title:
--   Unitary BC: UA ext c Emb
-- statement:
--   The Unitary BC construction uses the UA ext c Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteUnitaryArchimedeanPointsDistinctPlaces.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteUnitaryArchimedeanPointsDistinctPlaces.lean#L9-L27

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteUnitaryArchimedeanPointsDistinctPlaces
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryBC.UA_ext_cEmb {a b : UA E n}
    (hfin : GeneralLinearGroup.map (pFin E) a.1 = GeneralLinearGroup.map (pFin E) b.1)
    (hinf : ∀ τ : E →+* ℂ, cEmb τ a = cEmb τ b) : a = b := by sorry
