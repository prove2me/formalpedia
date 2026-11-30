-- Prove2me | Theorems.hex_83.hex_92.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_lattice
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finrank_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:25.640446+00:00
-- url     : https://prove2.me/theorems/8392d880-c8df-503b-b527-32fbc4d94106
-- title:
--   Pf: finrank lattice
-- statement:
--   The Pf construction uses the finrank lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L102-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L102-L135

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.finrank_lattice {O E : Type} [CommRing O] [IsDomain O] [AddCommGroup E] [Module O E] [Module (KK O) E]
    [IsScalarTower O (KK O) E] (V : Submodule (KK O) E) (L : Submodule O E) (hLV : ∀ x ∈ L, x ∈ V)
    (habs : ∀ v ∈ V, ∃ s : O, s ≠ 0 ∧ s • v ∈ L) : Module.finrank O L = Module.finrank (KK O) V := by sorry
