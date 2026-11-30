-- Prove2me | Theorems.hex_a7.hex_43.Thm_UpperTheory_N_Two_columns_xor
-- name    : UpperTheory.N.Two.columns_xor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:10:54.861242+00:00
-- url     : https://prove2.me/theorems/a743db5a-e4af-596d-975a-4a625f6a556a
-- title:
--   Two: columns xor
-- statement:
--   The Two construction uses the columns xor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwoDecl.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwoDecl.lean#L16-L27

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwoRoot
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimeImpliesPlacesSplit
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmHalfTypePlacesMeetConjugatePairsAndCount
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitPlacesDeclarationSplitRowPrime
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
import Definitions.hex_f2.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwoDecl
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
open UpperTheory UpperTheory.N UpperTheory.N.Two

theorem UpperTheory.N.Two.columns_xor (D : D7) (i : D.nd.Loc) (h2 : D.nd.l i = 2) (s : Bool) :
    ∀ w ∈ placesOver D.host.E (D.nd.l i), ∀ w', IsConjPl D.host w w' →
      Xor' (w ∈ columns (N := D.nd) D.nbr i s) (w' ∈ columns (N := D.nd) D.nbr i s) := by sorry
