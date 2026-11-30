-- Prove2me | Theorems.hex_6c.hex_aa.Thm_GlobalTheory_ShapeNeg_mk_eq_zero_of_triv
-- name    : GlobalTheory.ShapeNeg.mk_eq_zero_of_triv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:52.403661+00:00
-- url     : https://prove2.me/theorems/6caa440b-d02f-4dff-9e94-a790f3db707a
-- title:
--   Shape Neg: mk eq zero of triv
-- statement:
--   The Shape Neg construction uses the mk eq zero of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardUnramifiedLevelTrivialAction.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardUnramifiedLevelTrivialAction.lean#L32-L35

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_1b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnramA
import Definitions.hex_46.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardUnramifiedLevelTrivialAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module O M]

theorem GlobalTheory.ShapeNeg.mk_eq_zero_of_triv {ρ : Representation O G M} (hρ : ∀ g m, ρ g m = m)
    (z : Formalism.NG.coZ1s ρ) : (Submodule.Quotient.mk z : Formalism.NG.H1z ρ) = 0 ↔ (z : G → M) = 0 := by sorry
