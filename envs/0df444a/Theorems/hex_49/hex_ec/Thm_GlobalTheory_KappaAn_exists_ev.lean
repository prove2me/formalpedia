-- Prove2me | Theorems.hex_49.hex_ec.Thm_GlobalTheory_KappaAn_exists_ev
-- name    : GlobalTheory.KappaAn.exists_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:29.649065+00:00
-- url     : https://prove2.me/theorems/49ec71d6-7091-5050-86cb-70f3489f48a2
-- title:
--   Kappa An: exists ev
-- statement:
--   The Kappa An construction uses the exists ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsTauCanonicalTrivialisationIffNormalisedArc.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsTauCanonicalTrivialisationIffNormalisedArc.lean#L14-L24

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_c2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalTrivialisationIffNormalisedArc
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.KappaAn

theorem GlobalTheory.KappaAn.exists_ev {Y : Scheme.{0}} (j : Sp ℂ ⟶ Y) :
    ∃ e : (Y.presheaf.stalk (j (IsLocalRing.closedPoint ℂ)))ˣ →* ℂ, ∀ (X : Scheme.{0}) (r : Y ⟶ X) (U : X.Opens),
      r (j (IsLocalRing.closedPoint ℂ)) ∈ U → ∀ a : Γ(X, U)ˣ,
        e (gm r (j (IsLocalRing.closedPoint ℂ)) U a) = valAt' (j ≫ r) U a.val := by sorry
