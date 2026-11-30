-- Prove2me | Theorems.hex_c0.hex_c3.Thm_Formalism_MainNotions_StandardLattice_lamAbs_nonneg
-- name    : Formalism.MainNotions.StandardLattice.lamAbs_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:33.805176+00:00
-- url     : https://prove2.me/theorems/c0c36d41-8958-5454-9786-8dbf50590b20
-- title:
--   Standard Lattice: lam Abs nonneg
-- statement:
--   The Standard Lattice construction uses the lam Abs nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L351-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeOfExplicitAndCompact.lean#L351-L352

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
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
open scoped ENNReal
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder

theorem Formalism.MainNotions.StandardLattice.lamAbs_nonneg {N : ℕ} (lam : Fin N → ℝ) : 0 ≤ lamAbs lam := by sorry
