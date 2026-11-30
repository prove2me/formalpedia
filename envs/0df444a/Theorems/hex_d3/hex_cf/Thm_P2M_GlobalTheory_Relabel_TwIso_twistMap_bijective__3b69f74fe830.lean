-- Prove2me | Theorems.hex_d3.hex_cf.Thm_P2M_GlobalTheory_Relabel_TwIso_twistMap_bijective__3b69f74fe830
-- name    : P2M_GlobalTheory_Relabel_TwIso_twistMap_bijective__3b69f74fe830
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:39.321194+00:00
-- url     : https://prove2.me/theorems/d3cf2795-439b-53ff-a29d-1e2e6d46189f
-- title:
--   P2 M Global Theory Relabel Tw Iso twist Map bijective  3b69f74fe830: P2 M Global Theory Relabel Tw Iso twist Map bijective  3b69f74fe830
-- statement:
--   The P2 M Global Theory Relabel Tw Iso twist Map bijective  3b69f74fe830 construction uses the P2 M Global Theory Relabel Tw Iso twist Map bijective  3b69f74fe830 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistIsoTorsionRepresentativeMulEquiv.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistIsoTorsionRepresentativeMulEquiv.lean#L53-L65

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.Relabel GlobalTheory.Relabel.TwIso
variable {O : Type} [CommRing O] {N N' : NumD O} {k : ℕ} (β : N.Form k) (u : Oˣ)

theorem P2M_GlobalTheory_Relabel_TwIso_twistMap_bijective__3b69f74fe830 (r : Oˣ) (y : N.X) : Function.Bijective (twP β u r y) := by sorry

alias «GlobalTheory».«Relabel».«TwIso».«twistMap_bijective₂» := P2M_GlobalTheory_Relabel_TwIso_twistMap_bijective__3b69f74fe830
