-- Prove2me | Theorems.hex_67.hex_0c.Thm_UpperTheory_V_Pa_Core_X0_lam_smul_def
-- name    : UpperTheory.V.Pa.Core.X0.lam_smul_def
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:01.81508+00:00
-- url     : https://prove2.me/theorems/670c0e24-be0e-40d7-9976-e384e166374f
-- title:
--   X0: lam smul def
-- statement:
--   The X0 construction uses the lam smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/SpecializationMapCompUniversalSection.lean#L140-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/SpecializationMapCompUniversalSection.lean#L140-L140

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_0a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularIffIsQuasiRegularSeqOfIsLocalRing
import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.Core
attribute [instance] PMod.ring PMod.alg PMod.add PMod.mod
variable {l : ℕ} [Fact l.Prime] {L : Loc} {G0 : Glob l L} {T : TWGrp G0} (Λ : Lim T)
variable {n : ℕ} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {r : Resid G0.frame O n}
  {B : Type} [CommRing B] [Algebra O B] [IsCO O B] {u : Pair r B} {J : Ideal B} {D : ℕ} (A : TWAut u J Unit D T)
attribute [instance] RRObj.ring RRObj.alg RRObj.co
variable {Λ A} (W : RRObj Λ A)
variable {W} (m : RMaps W)

theorem UpperTheory.V.Pa.Core.X0.lam_smul_def (a : abelian₂ O Unit D) (x : X0 m) : a • x = algebraMap B (Spo A) (A.b.lam a) • x := by sorry
