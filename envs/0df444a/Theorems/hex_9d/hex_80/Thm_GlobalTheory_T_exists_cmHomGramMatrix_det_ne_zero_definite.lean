-- Prove2me | Theorems.hex_9d.hex_80.Thm_GlobalTheory_T_exists_cmHomGramMatrix_det_ne_zero_definite
-- name    : GlobalTheory.T.exists_cmHomGramMatrix_det_ne_zero_definite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:03:03.153483+00:00
-- url     : https://prove2.me/theorems/9d80df24-79c2-5158-8863-631958b108a6
-- title:
--   T: exists cm Hom Gram Matrix det ne zero definite
-- statement:
--   The T construction uses the exists cm Hom Gram Matrix det ne zero definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmHomGramMatrixDetNeZeroDefiniteStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmHomGramMatrixDetNeZeroDefiniteStatement.lean#L8-L13

import Mathlib
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmHomGramMatrixDetNeZeroDefinite
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_f5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmHomGramMatrixDetNeZeroDefiniteStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cmHomGramMatrix_det_ne_zero_definite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0),
    ∃ (gP : Matrix (Fin p) (Fin p) (𝓞 E)) (gQ : Matrix (Fin 0) (Fin 0) (𝓞 E)),
      GlobalTheory.FlatCM.IsGram X gP gQ ∧ gP.det ≠ 0 := by sorry
