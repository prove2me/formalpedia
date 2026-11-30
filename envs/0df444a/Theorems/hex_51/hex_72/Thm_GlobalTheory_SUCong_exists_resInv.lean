-- Prove2me | Theorems.hex_51.hex_72.Thm_GlobalTheory_SUCong_exists_resInv
-- name    : GlobalTheory.SUCong.exists_resInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:28:02.745269+00:00
-- url     : https://prove2.me/theorems/517236ad-241e-5998-b2ae-a7890b5bba1e
-- title:
--   SUCong: exists res Inv
-- statement:
--   The SUCong construction uses the exists res Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSkewTraceEq.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSkewTraceEq.lean#L11-L31

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_1e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReductionStatement
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCardStatement
import Definitions.hex_92.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldDataStatement
import Definitions.hex_cf.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.exists_resInv {A : Type} [CommRing A] (S : Subring A) (σ : A →+* A) (ϖ : A) (hϖ : ϖ ∈ S)
    (hσ : ∀ s ∈ S, σ s ∈ S) (hσϖ : σ ϖ = ϖ) :
    ∃ τ : Res S ϖ →+* Res S ϖ, ∀ a ∈ S, τ (red S ϖ a) = red S ϖ (σ a) := by sorry
