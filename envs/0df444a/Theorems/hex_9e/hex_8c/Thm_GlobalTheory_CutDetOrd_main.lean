-- Prove2me | Theorems.hex_9e.hex_8c.Thm_GlobalTheory_CutDetOrd_main
-- name    : GlobalTheory.CutDetOrd.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:17:51.63408+00:00
-- url     : https://prove2.me/theorems/9e8c436f-eeaa-530b-8997-22d568488a1e
-- title:
--   Cut Det Ord: main
-- statement:
--   The Cut Det Ord construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeValueIdealLeDeterminantBound.lean#L59-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeValueIdealLeDeterminantBound.lean#L59-L140

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
import Definitions.hex_8f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupport
import Definitions.hex_16.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeValueIdealLeDeterminantBound
import Theorems.hex_e2.hex_94.Thm_GlobalTheory_BlockDetPoly_main
import Theorems.hex_3d.hex_96.Thm_GlobalTheory_BlockDet_main
import Theorems.hex_9f.hex_7a.Thm_GlobalTheory_CutDet_main
import Theorems.hex_35.hex_ba.Thm_GlobalTheory_Cut_ResidualSelmer_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
open GlobalTheory GlobalTheory.CutDetOrd
open GlobalTheory.CutDet

theorem GlobalTheory.CutDetOrd.main : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → Formalism.MainNotions.IdempotentChoiceDepthZero.IsOrthogonalIdempotentDecomposition D.nd r ρ π S → π ∈ Xs → π ∈ D.nd.Z i → NoChiOff i r Xs → Module.length (D.nd.O i) (D.nd.O i ⧸ ccOff i Xs π) ≤ Module.length (D.nd.O i) ↥(cocRho i r S Xs) + ∑ c : Fin D.R.t, Module.length (D.nd.O i) ↥(cocChi i r S Xs c) := by sorry
