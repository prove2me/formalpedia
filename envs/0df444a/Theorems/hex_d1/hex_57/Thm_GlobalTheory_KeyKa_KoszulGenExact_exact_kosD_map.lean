-- Prove2me | Theorems.hex_d1.hex_57.Thm_GlobalTheory_KeyKa_KoszulGenExact_exact_kosD_map
-- name    : GlobalTheory.KeyKa.KoszulGenExact.exact_kosD_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:18:48.538322+00:00
-- url     : https://prove2.me/theorems/d1574a7c-fb57-5cf2-8e5e-6b3d788a596c
-- title:
--   Koszul Gen Exact: exact kos D map
-- statement:
--   The Koszul Gen Exact construction uses the exact kos D map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KosDExactGeneric.lean#L55-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KosDExactGeneric.lean#L55-L104

import Mathlib
import Definitions.hex_eb.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyDataBaseChangeSectionsMatricesStatement
import Definitions.hex_be.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TransversalZerosOfJacobianNeZeroDomainStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_54.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosDExactGeneric
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KoszulGenExact

theorem GlobalTheory.KeyKa.KoszulGenExact.exact_kosD_map {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) {g g' d : ℕ} (hg : g' = g) (c : ℕ → ℕ)
    (m : Fin g → ∀ j j', Matrix (Fin (c j ^ g)) (Fin (c j' ^ g)) O) (ev : ∀ j, Matrix (Fin d) (Fin (c j ^ g)) O)
    (m' : Fin g' → ∀ j j', Matrix (Fin (c j ^ g')) (Fin (c j' ^ g')) K)
    (ev' : ∀ j, Matrix (Fin d) (Fin (c j ^ g')) K) (u : Fin d → Kˣ)
    (hm : ∀ i j, j < g' → ∀ k k', m' i j (j + 1) k k' = f (m (i.cast hg) j (j + 1)
      (k.cast (congrArg (fun r => c j ^ r) hg)) (k'.cast (congrArg (fun r => c (j + 1) ^ r) hg))))
    (hev : ∀ a k, ev' 0 a k * u a = f (ev 0 a (k.cast (congrArg (fun r => c 0 ^ r) hg))))
    (t : K) (ht : TorsSq kdeg (kosD (N := fun j => c j ^ g') m' ev') t) (v)
    (hv : ((kosD (N := fun j => c j ^ g) m ev).map f).mulVec v = 0) :
    ∃ w, ((kosD (N := fun j => c j ^ g) m ev).map f).mulVec w = v := by sorry
