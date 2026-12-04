-- Prove2me | Theorems.hex_8d.hex_c2.Thm_GlobalTheory_TwOrbUnimod_herm_sum_right
-- name    : GlobalTheory.TwOrbUnimod.herm_sum_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:06:32.284484+00:00
-- url     : https://prove2.me/theorems/8dc2db64-0733-5a0e-b755-1ec18b67b4d1
-- title:
--   Tw Orb Unimod: herm sum right
-- statement:
--   The Tw Orb Unimod construction uses the herm sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L124-L125

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K) (β : B.A) {a : ℕ}

theorem GlobalTheory.TwOrbUnimod.herm_sum_right (y : B.A) (f : Fin a → B.A) : B.herm β y (∑ i, f i) = ∑ i, B.herm β y (f i) := by sorry
