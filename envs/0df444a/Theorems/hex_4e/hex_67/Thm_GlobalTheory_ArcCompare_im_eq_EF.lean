-- Prove2me | Theorems.hex_4e.hex_67.Thm_GlobalTheory_ArcCompare_im_eq_EF
-- name    : GlobalTheory.ArcCompare.im_eq_EF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:05:17.707732+00:00
-- url     : https://prove2.me/theorems/4e67438e-b946-5164-a732-1b8c7e7c18a7
-- title:
--   Arc Compare: im eq EF
-- statement:
--   The Arc Compare construction uses the im eq EF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HolomorphicArcAgreesAnalyticDictionary.lean#L188-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HolomorphicArcAgreesAnalyticDictionary.lean#L188-L219

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcAgreesAnalyticDictionary
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCompare
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
open AppellHumbertTrivial

theorem GlobalTheory.ArcCompare.im_eq_EF {w : ℂ} (hw : (A.BwMat w).PosDef) {g : ℕ} (k : A.V →ₗ[ℂ] (Fin g → ℂ))
    {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (h₁ : ∀ n m, (hermForm Hm (k (A.Pw w (AnArc.La.mk 0 n 0))) (k (A.Pw w m))).im = A.EF (AnArc.La.mk 0 n 0) m)
    (h₂ : ∀ l m, (hermForm Hm (k (A.Pw w (AnArc.La.mk 0 0 l))) (k (A.Pw w (AnArc.La.mk 0 0 m)))).im =
      A.EF (AnArc.La.mk 0 0 l) (AnArc.La.mk 0 0 m)) (a b : A.La) :
    (hermForm Hm (k (A.Pw w a)) (k (A.Pw w b))).im = A.EF a b := by sorry
