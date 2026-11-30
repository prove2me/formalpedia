-- Prove2me | Theorems.hex_78.hex_7b.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_theorem_iff_properties
-- name    : Formalism.MainNotions.DeltaInvariantLattices.wach_theorem_iff_properties
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:36.366139+00:00
-- url     : https://prove2.me/theorems/787bfb69-e10d-48a7-8b57-0ac2191f891f
-- title:
--   Delta Invariant Lattices: wach theorem iff properties
-- statement:
--   The Delta Invariant Lattices construction uses the wach theorem iff properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DeltaInvariantLattices.lean#L689-L705
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DeltaInvariantLattices.lean#L689-L705

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations PowerSeries Module TensorProduct

theorem Formalism.MainNotions.DeltaInvariantLattices.wach_theorem_iff_properties (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C : CmpOf D.loc D.locA HW F) : thm1 D HW F C ↔ P1 D HW F ∧ P2 D HW F ∧ P3 D HW F C ∧ P4 D HW F C ∧
    P5 D HW F ∧ P6 D HW F ∧ P7 D HW F ∧ P8 D HW F ∧ P9 D HW F ∧ product_first_zeroth_parts D HW F := by sorry
