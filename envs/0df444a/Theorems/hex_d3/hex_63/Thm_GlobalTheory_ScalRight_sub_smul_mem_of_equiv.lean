-- Prove2me | Theorems.hex_d3.hex_63.Thm_GlobalTheory_ScalRight_sub_smul_mem_of_equiv
-- name    : GlobalTheory.ScalRight.sub_smul_mem_of_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:12:48.420872+00:00
-- url     : https://prove2.me/theorems/d3638b47-400e-5f31-8aa1-d3519f0c8eef
-- title:
--   Scal Right: sub smul mem of equiv
-- statement:
--   The Scal Right construction uses the sub smul mem of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L200-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L200-L216

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight

theorem GlobalTheory.ScalRight.sub_smul_mem_of_equiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ G V} {τ : Representation ℂ G W} (S T : Subrepresentation σ)
    (φ : (subQuot S T).Equiv τ) (z : G) (c : ℂ) (hz : τ z = c • LinearMap.id) (x : V)
    (hx : x ∈ S.toSubmodule) : σ z x - c • x ∈ T.toSubmodule := by sorry
