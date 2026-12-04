-- Prove2me | Theorems.hex_6b.hex_0a.Thm_GlobalTheory_TwOrbUnimod_invT_mem_iff
-- name    : GlobalTheory.TwOrbUnimod.invT_mem_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:06:37.12407+00:00
-- url     : https://prove2.me/theorems/6b0a4fcc-d63c-5027-be81-6aef3bc9647a
-- title:
--   Tw Orb Unimod: inv T mem iff
-- statement:
--   The Tw Orb Unimod construction uses the inv T mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L75-L82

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
open GlobalTheory GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
variable {L : Type} [Field L] {a : ℕ}

theorem GlobalTheory.TwOrbUnimod.invT_mem_iff {S : Subring L} (x : GL (Fin a) L) :
    invT a L x ∈ GLint (Fin a) S ↔ x ∈ GLint (Fin a) S := by sorry
