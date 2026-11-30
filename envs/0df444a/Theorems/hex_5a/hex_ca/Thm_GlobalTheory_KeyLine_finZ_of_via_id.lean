-- Prove2me | Theorems.hex_5a.hex_ca.Thm_GlobalTheory_KeyLine_finZ_of_via_id
-- name    : GlobalTheory.KeyLine.finZ_of_via_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:25.348369+00:00
-- url     : https://prove2.me/theorems/5acaacca-9d95-533e-8d0f-d4c9ff3ae505
-- title:
--   Key Line: fin Z of via id
-- statement:
--   The Key Line construction uses the fin Z of via id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusOfVia.lean#L345-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusOfVia.lean#L345-L356

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyLine
variable {K R R' : Type} [CommRing K] [CommRing R] [CommRing R'] {n : ℕ}
variable {x : KeyIn K} (s₀ s₁ : Fin x.P.g → RR x n)
variable {s₀ s₁} {f : K →+* R} {τ : R} {y : KeyIn R} {s : Fin y.P.g → RR y n} {g : R →+* R'} {y' : KeyIn R'}
  {s' : Fin y'.P.g → RR y' n}

theorem GlobalTheory.KeyLine.finZ_of_via_id {z : KeyIn K} {φ w} (hg : z.P.g = x.P.g) (H : KeyVia z x (RingHom.id K) φ w)
    {r : Fin x.P.g → RR x n} {r' : Fin z.P.g → RR z n} (hs : ∀ i, SecVia z x φ w (r' i) (r (i.cast hg)))
    (h : FinZ x r) : FinZ z r' := by sorry
