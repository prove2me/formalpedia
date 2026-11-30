-- Prove2me | Theorems.hex_87.hex_b2.Thm_UpperTheory_N_place_type_conj
-- name    : UpperTheory.N.place_type_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:39:31.614135+00:00
-- url     : https://prove2.me/theorems/87b2ab87-2faa-5b24-ba70-c65542a55792
-- title:
--   N: place type conj
-- statement:
--   The N construction uses the place type conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/PlaceTypeConj.lean#L16-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/PlaceTypeConj.lean#L16-L54

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimeImpliesPlacesSplit
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugate
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmHalfTypePlacesMeetConjugatePairsAndCount
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitPlacesDeclarationSplitRowPrime
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
import Definitions.hex_a5.hex_2e.Def_Development_AutomorphicArithmetic_ResidueCharacters_PlaceTypeConj
import Theorems.hex_e0.hex_52.Thm_GlobalTheory_SplitType_place_type_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory.SplitRowProbe GlobalTheory.SplitType GlobalTheory.SplitDecl
open UpperTheory UpperTheory.N

theorem UpperTheory.N.place_type_conj (D : D7) (i : D.nd.Loc) (h2 : D.nd.l i ≠ 2) (hj : jacobiSym (-(D.host.d : ℤ)) (D.nd.l i) = 1)
    (w w' : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (hw' : w' ∈ placesOver D.host.E (D.nd.l i)) (hc : IsConjPl D.host w w') :
    (PlIn (N := D.nd) D.nbr i true w hw ∧ PlIn (N := D.nd) D.nbr i false w' hw') ∨
      (PlIn (N := D.nd) D.nbr i false w hw ∧ PlIn (N := D.nd) D.nbr i true w' hw') := by sorry
