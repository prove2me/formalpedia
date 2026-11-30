-- Prove2me | Theorems.hex_91.hex_3f.Thm_GlobalTheory_ClosureFinite_integralClosure_finite_of_etale
-- name    : GlobalTheory.ClosureFinite.integralClosure_finite_of_etale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:23.541689+00:00
-- url     : https://prove2.me/theorems/913f2a96-1087-55a6-b122-445e076dbe15
-- title:
--   Closure Finite: integral Closure finite of etale
-- statement:
--   The Closure Finite construction uses the integral Closure finite of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaLogNorms.lean#L12-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaLogNorms.lean#L12-L43

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_18.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaLogNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ClosureFinite

theorem GlobalTheory.ClosureFinite.integralClosure_finite_of_etale (R K L : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Module.Finite K L]
    [Algebra.Etale K L] : Module.Finite R (integralClosure R L) := by sorry
