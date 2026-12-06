-- Prove2me | Theorems.hex_73.hex_52.Thm_GlobalTheory_PointFormSign_DomCurv_domGram_eq
-- name    : GlobalTheory.PointFormSign.DomCurv.domGram_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:04:25.471854+00:00
-- url     : https://prove2.me/theorems/735234f9-cdc0-515f-b4a7-9f79f8090acb
-- title:
--   Dom Curv: dom Gram eq
-- statement:
--   The Dom Curv construction uses the dom Gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureBoundedDomainHodgeG.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureBoundedDomainHodgeG.lean#L30-L30

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_c1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointFormSign GlobalTheory.PointFormSign.DomCurv
variable {m r : ℕ}

theorem GlobalTheory.PointFormSign.DomCurv.domGram_eq (x : Fin m → Fin r → ℂ) : domGram m r x = ((domForm m r x)⁻¹)ᵀ := by sorry
