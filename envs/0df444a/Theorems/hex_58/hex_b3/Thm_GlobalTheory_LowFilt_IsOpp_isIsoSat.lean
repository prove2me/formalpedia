-- Prove2me | Theorems.hex_58.hex_b3.Thm_GlobalTheory_LowFilt_IsOpp_isIsoSat
-- name    : GlobalTheory.LowFilt.IsOpp.isIsoSat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:53:05.349663+00:00
-- url     : https://prove2.me/theorems/58b3b2bc-f1d2-5f85-97ff-20c8e5f26c47
-- title:
--   Is Opp: is Iso Sat
-- statement:
--   The Is Opp construction uses the is Iso Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHostUnitAddConjEqOne.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHostUnitAddConjEqOne.lean#L78-L95

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LowFilt
open GlobalTheory.LowDat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
variable {D : Datum H} {Z Z' : Submodule (𝓞 E) D.La}

theorem GlobalTheory.LowFilt.IsOpp.isIsoSat (h : IsOpp D Z Z') : IsIsoSat D Z := by sorry
