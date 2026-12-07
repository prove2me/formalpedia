-- Prove2me | Theorems.hex_b3.hex_d3.Thm_UpperTheory_V_Pr_ordPt_of_gd
-- name    : UpperTheory.V.Pr.ordPt_of_gd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:37:47.039958+00:00
-- url     : https://prove2.me/theorems/b3d3b978-0d9e-5846-82a0-338d2eda4c58
-- title:
--   Pr: ord Pt of gd
-- statement:
--   The Pr construction uses the ord Pt of gd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/TriangularOfReducibleRankThree.lean#L190-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/TriangularOfReducibleRankThree.lean#L190-L233

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_cd.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ValuationRingClearLastRowEntry
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_06.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatLoc
import Definitions.hex_6f.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonEx
import Definitions.hex_5a.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_TriangularOfReducibleRankThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V

theorem UpperTheory.V.Pr.ordPt_of_gd :
    Loc.LocalPublishedTheorems → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) (g₁ : G ℚ Ω), D.Marked g₁ → ∀ (U : D.ULoc) (S : D.Ring U g₁),
    ∀ (B : ValuationSubring Ω), (∀ x, x ∈ B ↔ ‖D.j x‖ ≤ 1) → ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra c.O A] (f : S.R →ₐ[c.O] A), IsLocalHom f →
      OrdPt l D.η D.Ψ D.cc g₁ B (U3.push f S.r.hom) := by sorry
