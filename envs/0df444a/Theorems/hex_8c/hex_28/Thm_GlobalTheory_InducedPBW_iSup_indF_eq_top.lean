-- Prove2me | Theorems.hex_8c.hex_28.Thm_GlobalTheory_InducedPBW_iSup_indF_eq_top
-- name    : GlobalTheory.InducedPBW.iSup_indF_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:07:55.011607+00:00
-- url     : https://prove2.me/theorems/8c2834d8-7c7e-56b5-8436-33f62521468e
-- title:
--   Induced PBW: i Sup ind F eq top
-- statement:
--   The Induced PBW construction uses the i Sup ind F eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UgMemSpanListProd.lean#L48-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UgMemSpanListProd.lean#L48-L71

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem GlobalTheory.InducedPBW.iSup_indF_eq_top (p q : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (act : Mat p q →ₗ[ℂ] Module.End ℂ V) : (⨆ k, indF act k) = ⊤ := by sorry
