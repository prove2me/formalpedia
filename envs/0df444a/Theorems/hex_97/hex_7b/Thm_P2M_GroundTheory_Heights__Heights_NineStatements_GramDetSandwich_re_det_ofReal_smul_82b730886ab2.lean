-- Prove2me | Theorems.hex_97.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_re_det_ofReal_smul_82b730886ab2
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_re_det_ofReal_smul_82b730886ab2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:53:41.642589+00:00
-- url     : https://prove2.me/theorems/977bc0c1-923a-5597-9331-da738d4c9bc2
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich re det of Real smul 82b730886ab2: P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich re det of Real smul 82b730
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich re det of Real smul 82b730886ab2 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Gram Det Sandwich re det of Real smul 82b730886ab2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGramDetSandwich.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGramDetSandwich.lean#L48-L50

import Mathlib
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_re_det_ofReal_smul_82b730886ab2 {k : ℕ} (t : ℝ) (X : Matrix (Fin k) (Fin k) ℂ) :
    ((t : ℂ) • X).det.re = t ^ k * X.det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«GramDetSandwich».«re_det_ofReal_smul» := P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_re_det_ofReal_smul_82b730886ab2
