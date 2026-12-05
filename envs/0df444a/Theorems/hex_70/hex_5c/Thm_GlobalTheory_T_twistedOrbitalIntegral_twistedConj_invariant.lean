-- Prove2me | Theorems.hex_70.hex_5c.Thm_GlobalTheory_T_twistedOrbitalIntegral_twistedConj_invariant
-- name    : GlobalTheory.T.twistedOrbitalIntegral_twistedConj_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:54.783318+00:00
-- url     : https://prove2.me/theorems/705c85dc-95c7-58c7-9ec7-a14d6e3f875d
-- title:
--   T: twisted Orbital Integral twisted Conj invariant
-- statement:
--   The T construction uses the twisted Orbital Integral twisted Conj invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralTwistedConjInvariantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralTwistedConjInvariantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariantStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedOrbitalIntegral_twistedConj_invariant : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (θ : G →* G) (K : Subgroup G) (δ g : G) (f : G → ℂ), (∀ x : G, (rStab fun k : K => f ((x * k)⁻¹ * δ * θ (x * k))).index ≠ 0) → twOrb θ K (g⁻¹ * δ * θ g) f = twOrb θ K δ f := by sorry
