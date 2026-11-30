-- Prove2me | Theorems.hex_a9.hex_d2.Thm_GlobalTheory_T_contAction_torsionLevelZMod_of_isLocallyConstant
-- name    : GlobalTheory.T.contAction_torsionLevelZMod_of_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:01.847128+00:00
-- url     : https://prove2.me/theorems/a9d2656a-8bfd-4049-bca9-7883d56dd850
-- title:
--   T: cont Action torsion Level ZMod of is Locally Constant
-- statement:
--   The T construction uses the cont Action torsion Level ZMod of is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContActionTorsionLevelZModOfIsLocallyConstantStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContActionTorsionLevelZModOfIsLocallyConstantStatement.lean#L10-L15

import Mathlib
import Definitions.hex_2d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContActionTorsionLevelZModOfIsLocallyConstant
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_77.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContActionTorsionLevelZModOfIsLocallyConstantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contAction_torsionLevelZMod_of_isLocallyConstant : ∀ {G : Type} [Group G] [TopologicalSpace G] {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
    (ρ : Representation O G M) (p r : ℕ) [NeZero (p ^ r)] (c : O) (h : ((p : O) ^ r) ∈ Ideal.span {c}),
    (∀ m : M, c • m = 0 → IsLocallyConstant (fun g => ρ g m)) →
    letI := GlobalTheory.ShapeNeg.levZ (M := M) p r h
    ReciprocityTheory.Gal.ContAction (GlobalTheory.ShapeNeg.levRepZ p r h ρ) := by sorry
