-- Prove2me | Theorems.hex_a4.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_GR_genAF_of_map_eq_invFun
-- name    : GlobalTheory.CompanionTheory.Ar.GR.genAF_of_map_eq_invFun
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:56:29.42302+00:00
-- url     : https://prove2.me/theorems/a470c7da-2a04-41fd-bdb7-2c9c1e05e482
-- title:
--   GR: gen AF of map eq inv Fun
-- statement:
--   The GR construction uses the gen AF of map eq inv Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GenerationAlongInvariants.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GenerationAlongInvariants.lean#L12-L13

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_e9.hex_84.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RhPull
import Definitions.hex_aa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GenerationAlongInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR

theorem GlobalTheory.CompanionTheory.Ar.GR.genAF_of_map_eq_invFun : ∀ (p : ℕ) (C : Type) [Field C] (R : Type) [CommRing R] [Algebra R C] (N N' : Type) [AddCommGroup N] [AddCommGroup N'] (M : Submodule R (N → C)) (M' : Submodule R (N' → C)) (j : N →+ N') (K : AddSubgroup N), M'.map (LinearMap.funLeft R C (j : N → N')) = invFun M K → GenAF p M' ⊥ → GenAF p M K := by sorry
