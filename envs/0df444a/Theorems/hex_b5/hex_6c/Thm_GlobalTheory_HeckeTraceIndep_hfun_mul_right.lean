-- Prove2me | Theorems.hex_b5.hex_6c.Thm_GlobalTheory_HeckeTraceIndep_hfun_mul_right
-- name    : GlobalTheory.HeckeTraceIndep.hfun_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:36:22.646554+00:00
-- url     : https://prove2.me/theorems/b56c6060-d7c7-5e8e-b408-65972bb78b97
-- title:
--   Hecke Trace Indep: hfun mul right
-- statement:
--   The Hecke Trace Indep construction uses the hfun mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCompactSupportHfun.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCompactSupportHfun.lean#L46-L49

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Definitions.hex_78.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportHfun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeTraceIndep
variable {G : Type} [Group G]
variable (K' U : Subgroup G) [Fintype (K' ⧸ U.subgroupOf K')] (s : Finset G) (a : G → ℂ)

theorem GlobalTheory.HeckeTraceIndep.hfun_mul_right {k : G} (hk : k ∈ K') (y : G) : hfun K' U s a (y * k) = hfun K' U s a y := by sorry
