-- Prove2me | Theorems.hex_aa.hex_fe.Thm_P2M_GlobalTheory_GamFilt_let__sub_mem_d80963110ff0
-- name    : P2M_GlobalTheory_GamFilt_let__sub_mem_d80963110ff0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:17:00.280813+00:00
-- url     : https://prove2.me/theorems/aafe90b2-0e0b-5b08-ad9d-f921dfc054c9
-- title:
--   P2 M Global Theory Gam Filt let  sub mem d80963110ff0: P2 M Global Theory Gam Filt let  sub mem d80963110ff0
-- statement:
--   The P2 M Global Theory Gam Filt let  sub mem d80963110ff0 construction uses the P2 M Global Theory Gam Filt let  sub mem d80963110ff0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L79-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L79-L100

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_77.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionSubMemSpanPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GlobalTheory GlobalTheory.GamFilt

theorem P2M_GlobalTheory_GamFilt_let__sub_mem_d80963110ff0 {O : Type} [CommRing O] {n : ℕ} (g : PowerSeries O →ₐ[O] PowerSeries O) (p : ℕ)
    (c : O) (h0 : PowerSeries.constantCoeff (g PowerSeries.X) = 0)
    (h1 : PowerSeries.coeff 1 (g PowerSeries.X) = 1 + p * c) :
    ∀ k : ℕ, ∀ a ∈ (Ideal.span {((p : ℕ) : LetA O n), letπ}) ^ k,
      letγ g a - a ∈ (Ideal.span {((p : ℕ) : LetA O n), letπ}) ^ (k + 1) := by sorry

alias «GlobalTheory».«GamFilt».«letγ_sub_mem» := P2M_GlobalTheory_GamFilt_let__sub_mem_d80963110ff0
