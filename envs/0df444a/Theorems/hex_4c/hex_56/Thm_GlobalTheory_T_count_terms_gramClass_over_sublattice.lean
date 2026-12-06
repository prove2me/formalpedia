-- Prove2me | Theorems.hex_4c.hex_56.Thm_GlobalTheory_T_count_terms_gramClass_over_sublattice
-- name    : GlobalTheory.T.count_terms_gramClass_over_sublattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:39:09.789178+00:00
-- url     : https://prove2.me/theorems/4c56158b-283b-5efb-bc6e-bfdc11997c1c
-- title:
--   T: count terms gram Class over sublattice
-- statement:
--   The T construction uses the count terms gram Class over sublattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublatticeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTermsGramClassOverSublatticeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublattice
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.count_terms_gramClass_over_sublattice : ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ Z : GramM D, RelZ D Z → ∀ s : ℕ, 1 ≤ s → s ≤ D.R.k → ∀ P : LatW D, P ≤ L0X D Λ (lf D F0) → rkW D P = D.R.k - s → ∀ De Hh : ℝ, 1 ≤ De → detW D P ≤ De → HHZ D large₂.sc.b C Z ≤ Hh → De ≤ Hh ^ 3 → (cntCl (FrSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z P) (TEqv D Λ (lf D F0)) : ℝ≥0∞) ≤ ENNReal.ofReal (NT D u ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) * Hh ^ (9 * s + 9 * s * D.R.rS + 16 * D.R.rS ^ 2)) := by sorry
