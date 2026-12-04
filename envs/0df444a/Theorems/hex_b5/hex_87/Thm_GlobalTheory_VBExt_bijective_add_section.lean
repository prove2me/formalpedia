-- Prove2me | Theorems.hex_b5.hex_87.Thm_GlobalTheory_VBExt_bijective_add_section
-- name    : GlobalTheory.VBExt.bijective_add_section
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:57:20.085397+00:00
-- url     : https://prove2.me/theorems/b58714cc-5af7-518f-9f50-14d932500a60
-- title:
--   VBExt: bijective add section
-- statement:
--   The VBExt construction uses the bijective add section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesRankAdd.lean#L20-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesRankAdd.lean#L20-L42

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply)
open GlobalTheory GlobalTheory.VBExt

theorem GlobalTheory.VBExt.bijective_add_section {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (V : X.Opens) (σ : Γ(S.X₃, V) →ₗ[Γ(X, V)] Γ(S.X₂, V)) (hσ : ∀ t, S.g.app V (σ t) = t) :
    Function.Bijective ((appLinear S.f V).coprod σ) := by sorry
