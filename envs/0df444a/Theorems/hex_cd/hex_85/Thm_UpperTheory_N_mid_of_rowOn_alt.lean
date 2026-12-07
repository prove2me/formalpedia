-- Prove2me | Theorems.hex_cd.hex_85.Thm_UpperTheory_N_mid_of_rowOn_alt
-- name    : UpperTheory.N.mid_of_rowOn_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:18:23.321484+00:00
-- url     : https://prove2.me/theorems/cd85aa09-3627-5fb1-bf7d-b687873fc059
-- title:
--   N: mid of row On alt
-- statement:
--   The N construction uses the mid of row On alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/FamilyBoundAtTwoThreeOfLocalBounds.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/FamilyBoundAtTwoThreeOfLocalBounds.lean#L11-L36

import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_8b.hex_df.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NRowOn
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Definitions.hex_ac.hex_f4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FamilyBoundAtTwoThreeOfLocalBounds
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N

theorem UpperTheory.N.mid_of_rowOn_alt (Q : D7 → ℕ → Prop)
    (hQ : ∀ D l, l.Prime → Q D l → D.host.condN.factorization l = D.host.QS.factorization l)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : _root_.UpperTheory.N.RowOnAlt Q A B) {eps : ℝ} (Fm : FamP eps) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x)
      (HW : HWOf (Fm.D x i).loc) (F : FonOf (Fm.D x i).loc (Fm.D x i).locA HW)
      (_ : CmpOf (Fm.D x i).loc (Fm.D x i).locA HW F) (X : KillingConditions.HubData (Fm.D x i)) (C₂ : ℝ),
      _root_.GlobalTheory.NLink.SetupAlt (Fm.L x i) (Fm.ex x hx i).nch HW X C₂ → ∀ k, TwistedPlaces.TwLoc (Fm.D x i) k → Q (Fm.D x i) ((Fm.D x i).nd.l k) →
        ∀ π ∈ (Fm.D x i).nd.Zgood k, Bd X.ρ k π (midF (Fm.L x i) C) := by sorry
