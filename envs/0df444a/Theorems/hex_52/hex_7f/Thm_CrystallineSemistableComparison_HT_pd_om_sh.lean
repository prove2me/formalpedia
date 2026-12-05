-- Prove2me | Theorems.hex_52.hex_7f.Thm_CrystallineSemistableComparison_HT_pd_om_sh
-- name    : CrystallineSemistableComparison.HT.pd_om_sh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:45:17.065793+00:00
-- url     : https://prove2.me/theorems/527f8902-5bf0-5b4a-a307-af197e19b78d
-- title:
--   HT: pd om sh
-- statement:
--   The HT construction uses the pd om sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L57-L65

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg

theorem CrystallineSemistableComparison.HT.pd_om_sh {b b' : Base} {L : b.Fun} {L' : b'.Fun} {σ : b.R →+* b'.R} (m : Mor L L' σ) {Λ : Type} [CommRing Λ]
    {c : Λ →+* b.R} {c' : Λ →+* b'.R} (h : ∀ a, σ (c a) = c' (RingHom.id Λ a)) {t : Λ} (h1 : c t ∈ b.I) (h2 : c' t ∈ b'.I)
    {r r' : ℕ} (k : ℕ) (e : r + k = r') (j : ℕ) (x : CH.H (B.pdS L c r).fn j) :
    (pdOm (c := c) (c' := c') m (RingHom.id Λ) h r').pull j ((pdSh L c h1 k e).pull j x) =
      (pdSh L' c' h2 k e).pull j ((pdOm (c := c) (c' := c') m (RingHom.id Λ) h r).pull j x) := by sorry
