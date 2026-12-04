-- Prove2me | Theorems.hex_9c.hex_8e.Thm_Formalism_MainNotions_RT_linkGLOBAL7_tied6
-- name    : Formalism.MainNotions.RT.linkGLOBAL7_tied6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:45.090163+00:00
-- url     : https://prove2.me/theorems/9c8eafdd-9416-5c5f-9669-7f6f3e2ffc83
-- title:
--   RT: link GLOBAL7 tied6
-- statement:
--   The RT construction uses the link GLOBAL7 tied6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LemmaBSecondBranchOfLength.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LemmaBSecondBranchOfLength.lean#L101-L114

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Classical
variable {eps : ℝ}

theorem Formalism.MainNotions.RT.linkGLOBAL7_tied6 (Fm : FamP eps) (Cabs CH C0 C5 : ℝ) (hCabs : 0 ≤ Cabs) (hCH : 0 < CH) (hC0 : 3 ≤ C0)
    (h2b : flipTwoThree.fam0 Fm StandardLattice.MassRatio₂) (h2v : flipTwoThree.fam0 Fm StandardLattice.BaseVolumeEqualsMass) (h3 : flipTwoThree.fam0 Fm StandardLattice.SigmaDegreeTwoSidedBoundOfGap)
    (hZa : flipTwoThree.FamilySlopeLowerOpenPart Fm) (hZb : flipTwoThree.FamilySlopeMaxOpenPart Fm C5)
    (tCV : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u))

    (tT : FamU Fm ConcreteFormsLevelZero)

    (hWT : ∀ (D : D7) (u : D.what₂.Word), FreeTT D u) (hμT : ∀ (D : D7) (u : D.what₂.Word), SlopeLineT D u)
    (hBT : ∀ (D : D7) (u : D.what₂.Word), SecondBranchIntegralityUnderForms D u) (hIT : ∀ (D : D7) (u : D.what₂.Word), IntegralityLevelZeroUnderForms D u)
    (hFT : ∀ (D : D7) (u : D.what₂.Word), FiSt0T D u) (hXT : ∀ (D : D7) (u : D.what₂.Word), CrossDia0T D u)
    (hUT : ∀ (D : D7) (u : D.what₂.Word), UnfAll0T D u) :
    TuSize Fm → LinkGLOBAL7 Fm Cabs CH C0 Cabs 0 := by sorry
