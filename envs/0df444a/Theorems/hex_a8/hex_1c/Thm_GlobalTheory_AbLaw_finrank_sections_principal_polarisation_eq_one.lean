-- Prove2me | Theorems.hex_a8.hex_1c.Thm_GlobalTheory_AbLaw_finrank_sections_principal_polarisation_eq_one
-- name    : GlobalTheory.AbLaw.finrank_sections_principal_polarisation_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:03:18.234424+00:00
-- url     : https://prove2.me/theorems/a81cb41a-9a1b-5d2e-9e08-d1a3008137a2
-- title:
--   Ab Law: finrank sections principal polarisation eq one
-- statement:
--   The Ab Law construction uses the finrank sections principal polarisation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/FinrankSectionsPrincipalPolarisationEqOne.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/FinrankSectionsPrincipalPolarisationEqOne.lean#L12-L16

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_8e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOneStatement
import Definitions.hex_55.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneLeFinrankSecMStatement
import Definitions.hex_9c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankSectionsPrincipalPolarisationEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw

theorem GlobalTheory.AbLaw.finrank_sections_principal_polarisation_eq_one :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))),
      Module.finrank Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
        (SecM P.A P.L 1 (baseOver (Spec (CommRingCat.of K)))) = 1 := by sorry
