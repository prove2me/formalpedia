-- Prove2me | Theorems.hex_65.hex_3c.Thm_GlobalTheory_RayDescent_containsRayField_comp
-- name    : GlobalTheory.RayDescent.containsRayField_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:07:09.057479+00:00
-- url     : https://prove2.me/theorems/653c7688-84ca-5535-b640-fa7f8f1b9b2a
-- title:
--   Ray Descent: contains Ray Field comp
-- statement:
--   The Ray Descent construction uses the contains Ray Field comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContainsRayFieldComp.lean#L55-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContainsRayFieldComp.lean#L55-L76

import Mathlib
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContainsRayFieldComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RayDescent

theorem GlobalTheory.RayDescent.containsRayField_comp (K E L : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field L] [NumberField L]
    (φ : K →+* E) (ψ : E →+* L) (n : ℕ) (h : GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField ψ n) :
    GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta.ContainsRayField (ψ.comp φ) n := by sorry
