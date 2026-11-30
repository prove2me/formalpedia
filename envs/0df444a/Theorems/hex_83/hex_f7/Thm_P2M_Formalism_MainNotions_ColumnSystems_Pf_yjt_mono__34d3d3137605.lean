-- Prove2me | Theorems.hex_83.hex_f7.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_yjt_mono__34d3d3137605
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_yjt_mono__34d3d3137605
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:41.712474+00:00
-- url     : https://prove2.me/theorems/83f7b450-ae0b-597e-8604-7574ca294bfa
-- title:
--   P2 M Formalism Main Notions Column Systems Pf yjt mono  34d3d3137605: P2 M Formalism Main Notions Column Systems Pf yjt mono  34d3d3137605
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf yjt mono  34d3d3137605 construction uses the P2 M Formalism Main Notions Column Systems Pf yjt mono  34d3d3137605 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/MapFloorMono.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/MapFloorMono.lean#L19-L21

import Definitions.hex_bc.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SrcHalf
import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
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

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_yjt_mono__34d3d3137605 {K : Type*} [CommRing K] {N r : ℕ} [NeZero r] (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ)
    {M M' : Fin q → WithTop ℤ} (h : ∀ k, M' k ≤ M k) : Yjt K (r := r) LL J M' ≤ Yjt K (r := r) LL J M := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«yjt_mono'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_yjt_mono__34d3d3137605
