-- Prove2me | Theorems.hex_80.hex_03.Thm_GlobalTheory_TorFin_WordSpan_prod_apply
-- name    : GlobalTheory.TorFin.WordSpan.prod_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:16:11.545865+00:00
-- url     : https://prove2.me/theorems/8003db27-538e-5e44-85cc-1577730dbde5
-- title:
--   Word Span: prod apply
-- statement:
--   The Word Span construction uses the prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L30-L38

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_13.hex_35.Thm_GlobalTheory_CapelliCentral_prod_apply
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]

theorem GlobalTheory.TorFin.WordSpan.prod_apply {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
    (hs : IsMulOn J s) {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s)}
    (hρ : IsRightDer J s ρ) (L : List (Matrix (Fin n) (Fin n) ℂ)) (hL : ∀ Z ∈ L, IsSkew J Z)
    (f : smLoc J s) : ((L.map ρ).prod f).1 = (L.map (lineOf s)).foldr rder f.1 := by sorry
