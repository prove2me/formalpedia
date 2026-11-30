-- Prove2me | Theorems.hex_c1.hex_e8.Thm_GlobalTheory_IwahoriUnit_torusElt_pow
-- name    : GlobalTheory.IwahoriUnit.torusElt_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:10:24.6414+00:00
-- url     : https://prove2.me/theorems/c1e88ee6-56ee-5417-8f01-ebf7229c75a3
-- title:
--   Iwahori Unit: torus Elt pow
-- statement:
--   The Iwahori Unit construction uses the torus Elt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTracePowRestrictNeZero.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTracePowRestrictNeZero.lean#L65-L67

import Mathlib
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
import Definitions.hex_8c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTracePowRestrictNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.GLDoubling
open GlobalTheory GlobalTheory.IwahoriUnit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}

theorem GlobalTheory.IwahoriUnit.torusElt_pow (ϖ : kˣ) (ν : Fin N → ℤ) (m : ℕ) :
    torusElt k (Fin N) ϖ ν ^ m = diagT k (Fin N) ((fun i => ϖ ^ ν i) ^ m) := by sorry
