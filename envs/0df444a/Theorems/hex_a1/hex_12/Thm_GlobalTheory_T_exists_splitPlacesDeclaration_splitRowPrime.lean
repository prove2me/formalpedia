-- Prove2me | Theorems.hex_a1.hex_12.Thm_GlobalTheory_T_exists_splitPlacesDeclaration_splitRowPrime
-- name    : GlobalTheory.T.exists_splitPlacesDeclaration_splitRowPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:32:01.944303+00:00
-- url     : https://prove2.me/theorems/a112436d-ff64-5fce-af93-c14f88cae392
-- title:
--   T: exists split Places Declaration split Row Prime
-- statement:
--   The T construction uses the exists split Places Declaration split Row Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSplitPlacesDeclarationSplitRowPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSplitPlacesDeclarationSplitRowPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitPlacesDeclarationSplitRowPrime
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitPlacesDeclarationSplitRowPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_splitPlacesDeclaration_splitRowPrime : ∀ (D : D7) (i : D.nd.Loc) (ep : Bool), GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes.SplitRowPrime D.host (D.nd.l i) → (∃ dc : TruncatedSeriesCountingIdentities.Decl D i, EmbeddingTypes.hypDecl i dc ep) ∧ EmbeddingTypes.hypL i := by sorry
