-- Prove2me | Theorems.hex_d1.hex_34.Thm_GlobalTheory_LowFilt_cmHostUnit_add_conj_eq_one
-- name    : GlobalTheory.LowFilt.cmHostUnit_add_conj_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:54:09.51778+00:00
-- url     : https://prove2.me/theorems/d134b87d-eb5f-516a-bc29-c976cd76af75
-- title:
--   Low Filt: cm Host Unit add conj eq one
-- statement:
--   The Low Filt construction uses the cm Host Unit add conj eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHostUnitAddConjEqOne.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHostUnitAddConjEqOne.lean#L119-L123

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_PelPrim_cmHostUnit_add_conj_eq_one
import Theorems.hex_1e.hex_11.Thm_GlobalTheory_PelTangent_cmHostUnit_add_conj_eq_one
import Theorems.hex_9d.hex_bb.Thm_GlobalTheory_SemiAbelianTripleChecks_cmHostUnit_add_conj_eq_one
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_cmHostUnit_add_conj_eq_one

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

theorem GlobalTheory.LowFilt.cmHostUnit_add_conj_eq_one (H : Host E) : H.w0 + H.bar H.w0 = 1 := by sorry
