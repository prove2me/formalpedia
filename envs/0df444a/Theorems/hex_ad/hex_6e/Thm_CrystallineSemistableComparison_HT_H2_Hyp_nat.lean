-- Prove2me | Theorems.hex_ad.hex_6e.Thm_CrystallineSemistableComparison_HT_H2_Hyp_nat
-- name    : CrystallineSemistableComparison.HT.H2.Hyp.nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:58:24.479523+00:00
-- url     : https://prove2.me/theorems/ad6e6c92-328f-5f83-bced-2c39c64c708e
-- title:
--   Hyp: nat
-- statement:
--   The Hyp construction uses the nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CompId.lean#L169-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/CompId.lean#L169-L174

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
variable (S : ∀ m, Lv Y (m + 1))
variable {S}
open CrystallineSemistableComparison.HT.H2.Hyp
variable (H : Hyp S) {M : Model l K} (hM : M.Sm)
include H hM

theorem CrystallineSemistableComparison.HT.H2.Hyp.nat {N : Model l K} (hN : N.Sm) {r j : ℕ} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p)
    {x : Y.Fam N r j} (hx : CB.Comp x) (x' : Y.Fam M r j) (hx' : CB.Comp x')
    (e : ∀ n, x' n = (pdOm (c := Y.c n) (c' := Y.c n) (pullM Y u hu n) (RingHom.id Y.Λ) (fun _ => rfl) r).pull j (x n))
    (a : ℕ) (φ : Module.Dual K (Hdg M.q a j)) :
    gam S x' a φ = gam S x a (φ ∘ₗ pullH (Model.genMap u hu) (Model.genMap_q u hu) a j) := by sorry
