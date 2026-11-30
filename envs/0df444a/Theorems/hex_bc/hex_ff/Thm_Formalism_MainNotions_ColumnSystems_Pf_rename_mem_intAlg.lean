-- Prove2me | Theorems.hex_bc.hex_ff.Thm_Formalism_MainNotions_ColumnSystems_Pf_rename_mem_intAlg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rename_mem_intAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:17.487708+00:00
-- url     : https://prove2.me/theorems/bcffa07f-d1c4-5040-ae18-7c2f3534a076
-- title:
--   Pf: rename mem int Alg
-- statement:
--   The Pf construction uses the rename mem int Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SymInt.lean#L27-L30

import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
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

theorem Formalism.MainNotions.ColumnSystems.Pf.rename_mem_intAlg (O : Type) [CommRing O] [IsDomain O] {σ τ : Type*} (f : σ → τ) {P : MvPolynomial σ (KK O)}
    (h : P ∈ IntAlg O σ) : rename f P ∈ IntAlg O τ := by sorry
