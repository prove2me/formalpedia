-- Prove2me | Theorems.hex_ca.hex_fc.Thm_GlobalTheory_CuspMult_idemOf_coeff_real
-- name    : GlobalTheory.CuspMult.idemOf_coeff_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:35:41.606131+00:00
-- url     : https://prove2.me/theorems/cafc4cfa-4f82-5b08-9526-1ea273c9b3c9
-- title:
--   Cusp Mult: idem Of coeff real
-- statement:
--   The Cusp Mult construction uses the idem Of coeff real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdemOfCoeffReal.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdemOfCoeffReal.lean#L9-L20

import Mathlib
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_c6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.CuspMult

theorem GlobalTheory.CuspMult.idemOf_coeff_real : ∀ {K G : Type} [Field K] [Group G] [Fintype G] (σ : K →+* ℂ)
    (X : Finset (G → K)), (∀ χ ∈ X, IsAbsIrrChar χ) → GoodStable X →
    ∀ g, star (σ ((idemOf X).coeff g)) = σ ((idemOf X).coeff g) := by sorry
