-- Prove2me | Theorems.hex_9c.hex_3f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_aeval_pow_monomial
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.aeval_pow_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:17.988476+00:00
-- url     : https://prove2.me/theorems/9c3fc3ee-0f69-575c-aaf0-043612dd121a
-- title:
--   Pf: aeval pow monomial
-- statement:
--   The Pf construction uses the aeval pow monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L44-L51

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {σ τ R : Type*} [CommRing R]

theorem Formalism.MainNotions.SelectionLemmas.Pf.aeval_pow_monomial (g : σ → τ) (e : σ → ℕ) (m : σ →₀ ℕ) (c : R) :
    aeval (fun v => (X (g v) : MvPolynomial τ R) ^ e v) (monomial m c) = monomial (imgMon g e m) c := by sorry
