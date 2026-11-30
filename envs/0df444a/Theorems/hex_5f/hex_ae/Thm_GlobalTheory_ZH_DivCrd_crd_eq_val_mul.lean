-- Prove2me | Theorems.hex_5f.hex_ae.Thm_GlobalTheory_ZH_DivCrd_crd_eq_val_mul
-- name    : GlobalTheory.ZH.DivCrd.crd_eq_val_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:39:30.854736+00:00
-- url     : https://prove2.me/theorems/5fae0014-5998-552b-ae63-8eecddf21045
-- title:
--   Div Crd: crd eq val mul
-- statement:
--   The Div Crd construction uses the crd eq val mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DivIffMemNonzeroLocus.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DivIffMemNonzeroLocus.lean#L32-L42

import Mathlib
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_d2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DivIffMemNonzeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DivCrd
open GlobalTheory.Points CrdCalc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {N : RatModel o Ω} {X : Scheme.{0}} {a : N.Z ⟶ X}
  {H : LB X} {J : Type} {s : J → H.Sec} {t : J → Ω}

theorem GlobalTheory.ZH.DivCrd.crd_eq_val_mul (hH : H.IsLB) (ht : Crd H s (N.pt ≫ a) t) {K : Type} [Field K] {x : Sp K ⟶ N.Z}
    {v : J → K} {k : J} (hv : Crd H s (x ≫ a) v)
    (hz : a (x (IsLocalRing.closedPoint K)) ∈ nonzeroLocus (s k)) :
    v k ≠ 0 ∧ ∀ j, v j = N.val x (t j / t k) * v k := by sorry
