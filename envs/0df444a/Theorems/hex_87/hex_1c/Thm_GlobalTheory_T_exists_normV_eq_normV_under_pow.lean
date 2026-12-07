-- Prove2me | Theorems.hex_87.hex_1c.Thm_GlobalTheory_T_exists_normV_eq_normV_under_pow
-- name    : GlobalTheory.T.exists_normV_eq_normV_under_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:27.376089+00:00
-- url     : https://prove2.me/theorems/871cde5c-ca78-534f-8420-33c5bfec0efb
-- title:
--   T: exists norm V eq norm V under pow
-- statement:
--   The T construction uses the exists norm V eq norm V under pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNormVEqNormVUnderPowStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNormVEqNormVUnderPowStatement.lean#L11-L12

import Mathlib
import Definitions.hex_3f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormVEqNormVUnderPow
import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormVEqNormVUnderPowStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_normV_eq_normV_under_pow : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] (w : HeightOneSpectrum (𝓞 M)), ∃ f : ℕ, normV w = normV (w.under (𝓞 K)) ^ f := by sorry
