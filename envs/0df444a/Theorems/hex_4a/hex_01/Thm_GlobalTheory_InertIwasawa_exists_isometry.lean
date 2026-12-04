-- Prove2me | Theorems.hex_4a.hex_01.Thm_GlobalTheory_InertIwasawa_exists_isometry
-- name    : GlobalTheory.InertIwasawa.exists_isometry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:32:13.229365+00:00
-- url     : https://prove2.me/theorems/4a01a322-98d3-502e-950a-1884a0b2463f
-- title:
--   Inert Iwasawa: exists isometry
-- statement:
--   The Inert Iwasawa construction uses the exists isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L66-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean#L66-L82

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertIwasawa
open Matrix Formalism.UG GlobalTheory.Doubling
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable {O : Type} [CommRing O] {s : O →+* O}

theorem GlobalTheory.InertIwasawa.exists_isometry (e : n ⊕ n ≃ ι) (hs : ∀ x, s (s x) = x) {τ : O} (hτ : τ + s τ = 1) {Q : Matrix ι ι O}
    (hQ : cT s Q = Q) (hu : IsUnit Q) {Y Y' : Matrix ι n O} {U U' : Matrix n ι O} (hU : U * Y = 1)
    (hY : cT s Y * Q * Y = 0) (hU' : U' * Y' = 1) (hY' : cT s Y' * Q * Y' = 0) :
    ∃ k ∈ UJ s Q, k.1 * Y' = Y := by sorry
