-- Prove2me | Theorems.hex_55.hex_65.Thm_GlobalTheory_TwOrbUnimod_mem_GLint_iff_dual
-- name    : GlobalTheory.TwOrbUnimod.mem_GLint_iff_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:05:06.002509+00:00
-- url     : https://prove2.me/theorems/5565bd21-da12-5b92-ada6-09b627982b78
-- title:
--   Tw Orb Unimod: mem GLint iff dual
-- statement:
--   The Tw Orb Unimod construction uses the mem GLint iff dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L42-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L42-L73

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

theorem GlobalTheory.TwOrbUnimod.mem_GLint_iff_dual {S : Subring L} (c : L →+* L) (hc : ∀ x, c (c x) = x) (hS : ∀ x, c x ∈ S ↔ x ∈ S)
    (Y : GL (Fin a) L) :
    Y ∈ GLint (Fin a) S ↔ ∀ u : Fin a → L, (∀ j, u j ∈ S) ↔ ∀ i, (Y.1 *ᵥ (c ∘ u)) i ∈ S := by sorry
