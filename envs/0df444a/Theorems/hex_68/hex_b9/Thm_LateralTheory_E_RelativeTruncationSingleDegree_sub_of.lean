-- Prove2me | Theorems.hex_68.hex_b9.Thm_LateralTheory_E_RelativeTruncationSingleDegree_sub_of
-- name    : LateralTheory.E.RelativeTruncationSingleDegree.sub_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:25.440494+00:00
-- url     : https://prove2.me/theorems/68b9c9e5-858b-56e9-b9db-93d17036a1da
-- title:
--   Relative Truncation Single Degree: sub of
-- statement:
--   The Relative Truncation Single Degree construction uses the sub of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ArchimedeanRelations.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ArchimedeanRelations.lean#L11-L15

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_24.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_DescIntPf
import Definitions.hex_5f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_FiltGenPf
import Definitions.hex_d7.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_DiscLvlPf
import Definitions.hex_7c.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_ShiftLvlPf
import Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
import Definitions.hex_a8.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.LeafGhostCut LateralTheory.E.DescIntPf LateralTheory.E.KernelLocalization
open LateralTheory LateralTheory.E LateralTheory.E.RelativeTruncationSingleDegree

theorem LateralTheory.E.RelativeTruncationSingleDegree.sub_of (R : Type) [CommRing R] (F : Shv R) {U E : Spc} (f : U ⟶ E) (n : ℤ) (h : RelZS R F n f)
    (hf : ∀ z : Hrel R f F n, pull R f F n (fgt R f F n z) = 0) : Subsingleton (Hrel R f F n) := by sorry
