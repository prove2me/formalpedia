-- Prove2me | Theorems.hex_60.hex_45.Thm_GlobalTheory_SplitDecl_main
-- name    : GlobalTheory.SplitDecl.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:25:41.818201+00:00
-- url     : https://prove2.me/theorems/60458a55-a5b6-504f-a300-afd3c6743e2d
-- title:
--   Split Decl: main
-- statement:
--   The Split Decl construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSplitPlacesDeclarationSplitRowPrime.lean#L84-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSplitPlacesDeclarationSplitRowPrime.lean#L84-L120

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_a4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlaces
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitRowAt
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitPlacesDeclarationSplitRowPrime
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.SplitDecl
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)}
  {hw : w ∈ placesOver D.host.E (D.nd.l i)}

theorem GlobalTheory.SplitDecl.main : ∀ (D : D7) (i : D.nd.Loc) (ep : Bool), GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes.SplitRowPrime D.host (D.nd.l i) →
    (∃ dc : TruncatedSeriesCountingIdentities.Decl D i, EmbeddingTypes.hypDecl i dc ep) ∧ EmbeddingTypes.hypL i := by sorry
