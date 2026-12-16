-- Prove2me | Theorems.hex_83.hex_93.Thm_GlobalTheory_T_isCompleteDVRCharZero_of_finiteInjectiveExtension
-- name    : GlobalTheory.T.isCompleteDVRCharZero_of_finiteInjectiveExtension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:18:47.551534+00:00
-- url     : https://prove2.me/theorems/8393d5a9-0840-5d61-8987-69deeb22210b
-- title:
--   T: is Complete DVRChar Zero of finite Injective Extension
-- statement:
--   The T construction uses the is Complete DVRChar Zero of finite Injective Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompleteDVRCharZeroOfFiniteInjectiveExtensionStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompleteDVRCharZeroOfFiniteInjectiveExtensionStatement.lean#L13-L14

import Mathlib
import Definitions.hex_5d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompleteDVRCharZeroOfFiniteInjectiveExtension
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_e9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompleteDVRCharZeroOfFiniteInjectiveExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompleteDVRCharZero_of_finiteInjectiveExtension : ∀ (R R' : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), GlobalTheory.LN.CDvr R → FinExt ρ → GlobalTheory.LN.CDvr R' := by sorry
