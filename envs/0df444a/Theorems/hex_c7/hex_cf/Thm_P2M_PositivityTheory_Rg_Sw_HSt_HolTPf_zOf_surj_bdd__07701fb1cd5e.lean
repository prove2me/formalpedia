-- Prove2me | Theorems.hex_c7.hex_cf.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj_bdd__07701fb1cd5e
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj_bdd__07701fb1cd5e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:32.944607+00:00
-- url     : https://prove2.me/theorems/c7cffbe6-72f0-5929-9655-1444f2284395
-- title:
--   P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj bdd  07701fb1cd5e: P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj bdd  07701fb1cd5e
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj bdd  07701fb1cd5e construction uses the P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj bdd  07701fb1cd5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L271-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L271-L381

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj_bdd__07701fb1cd5e (W₀ : Fin n → Fin n → ℂ) (hW₀ : W₀ ∈ Dom n) : ∃ r > 0, Metric.closedBall W₀ r ⊆ Dom n ∧
    ∃ S : Set (GR n), IsCompact S ∧ ∀ W ∈ Metric.closedBall W₀ r, ∃ y ∈ S, zOf y = W := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«HolTPf».«zOf_surj_bdd'» := P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj_bdd__07701fb1cd5e
