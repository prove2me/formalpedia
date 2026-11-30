-- Prove2me | Theorems.hex_a3.hex_3f.Thm_GlobalTheory_DivDescent_divisor_descent
-- name    : GlobalTheory.DivDescent.divisor_descent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:11.776137+00:00
-- url     : https://prove2.me/theorems/a33f5c77-0071-586e-8fec-d40808b5303b
-- title:
--   Div Descent: divisor descent
-- statement:
--   The Div Descent construction uses the divisor descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDescentFlatNormalDomains.lean#L74-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorDescentFlatNormalDomains.lean#L74-L147

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_c0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatMapColonIdeal
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSubmonoidDvdMulOfForallHeightEqOneStatement
import Definitions.hex_37.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOnePrimeAssociate
import Definitions.hex_3d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDescentFlatNormalDomains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.DivDescent

theorem GlobalTheory.DivDescent.divisor_descent : ∀ (A' B' : Type) [CommRing A'] [IsDomain A'] [IsNoetherianRing A']
    [IsIntegrallyClosed A'] [CommRing B'] [IsDomain B'] [IsNoetherianRing B'] [IsIntegrallyClosed B']
    [Algebra A' B'] [Module.Flat A' B'] (s : A'), s ≠ 0 →
    (∀ 𝔭 : Ideal A', 𝔭.IsPrime → 𝔭.height = 1 → s ∈ 𝔭 → (𝔭.map (algebraMap A' B')).IsPrime) →
    ∀ b c : B', b * c = algebraMap A' B' s →
    b ∈ ((Ideal.span {b}).comap (algebraMap A' B')).map (algebraMap A' B') := by sorry
