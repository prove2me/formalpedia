-- Prove2me | Theorems.hex_6e.hex_0c.Thm_GlobalTheory_SqZeroPt_kappa_d
-- name    : GlobalTheory.SqZeroPt.kappa_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:58.669156+00:00
-- url     : https://prove2.me/theorems/6e0c079d-6890-50ae-9601-7eac1e280b0f
-- title:
--   Sq Zero Pt: kappa d
-- statement:
--   The Sq Zero Pt construction uses the kappa d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiCompactZeroSec.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiCompactZeroSec.lean#L112-L119

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.LieVB GlobalTheory.Conormal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqZeroPt
variable (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M]
  [IsCentralScalar O M]

theorem GlobalTheory.SqZeroPt.kappa_d (b : Γ((TM O M).left, ⊤)) :
    kappa O M (d (sec_hom (zeroSec O M)) le_top b) = (toTsze O M b).snd := by sorry
