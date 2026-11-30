-- Prove2me | Theorems.hex_a0.hex_82.Thm_GlobalTheory_T_ambientType_conjugatePlace_at_splitPrime
-- name    : GlobalTheory.T.ambientType_conjugatePlace_at_splitPrime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:17:29.691385+00:00
-- url     : https://prove2.me/theorems/a08216eb-48fb-544c-9bab-fd17da3a9c9d
-- title:
--   T: ambient Type conjugate Place at split Prime
-- statement:
--   The T construction uses the ambient Type conjugate Place at split Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientTypeConjugatePlaceAtSplitPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientTypeConjugatePlaceAtSplitPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientTypeConjugatePlaceAtSplitPrime
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_b1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientTypeConjugatePlaceAtSplitPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ambientType_conjugatePlace_at_splitPrime : ∀ (D : D7) (i : D.nd.Loc) (ep : Bool), GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes.SplitRowPrime D.host (D.nd.l i) → EmbeddingTypes.ambTypeD (D := D) i ep := by sorry
