-- Prove2me | Theorems.hex_6e.hex_db.Thm_Formalism_MainNotions_Gaps_T0_exists_ok_err
-- name    : Formalism.MainNotions.Gaps.T0.exists_ok_err
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:07.485305+00:00
-- url     : https://prove2.me/theorems/6edb75ee-9d60-511a-9c19-2d7d0a818ae9
-- title:
--   T0: exists ok err
-- statement:
--   The T0 construction uses the exists ok err property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L138-L147

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.exists_ok_err (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T e : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (hL : InLat X ka la S wL wF T)
    (hle : ThW X S ka wL wF T la ≤ MW X ka la) :
    ∃ L : LocDat X ka la, L.Ok S wL wF T e ∧ ∀ c : ℝ, L.err T c =
      ((Module.length (X.Ol la)
        (↥(MW X ka la) ⧸ (ThW X S ka wL wF T la).comap (MW X ka la).subtype)).toNat : ℝ) := by sorry
