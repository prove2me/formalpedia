-- Prove2me | Theorems.hex_7e.hex_ef.Thm_P2M_Formalism_MainNotions_StandardLattice_card_GL_eq_pow_mul_prod__2aa42040430f
-- name    : P2M_Formalism_MainNotions_StandardLattice_card_GL_eq_pow_mul_prod__2aa42040430f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:40.886132+00:00
-- url     : https://prove2.me/theorems/7eef5905-55d6-5b78-92f2-f20a6237fa04
-- title:
--   P2 M Formalism Main Notions Standard Lattice card GL eq pow mul prod  2aa42040430f: P2 M Formalism Main Notions Standard Lattice card GL eq pow mul prod  2aa42040430f
-- statement:
--   The P2 M Formalism Main Notions Standard Lattice card GL eq pow mul prod  2aa42040430f construction uses the P2 M Formalism Main Notions Standard Lattice card GL eq pow mul prod  2aa42040430f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L236-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L236-L258

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem P2M_Formalism_MainNotions_StandardLattice_card_GL_eq_pow_mul_prod__2aa42040430f (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (Fintype.card (GL (Fin n) F) : ℝ) =
      (Fintype.card F : ℝ) ^ (n * n) * ∏ i ∈ range n, (1 - ((Fintype.card F : ℝ)⁻¹) ^ (i + 1)) := by sorry

alias «Formalism».«MainNotions».«StandardLattice».«card_GL_eq_pow_mul_prod'» := P2M_Formalism_MainNotions_StandardLattice_card_GL_eq_pow_mul_prod__2aa42040430f
