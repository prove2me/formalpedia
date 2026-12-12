-- Prove2me | Theorems.hex_99.hex_25.Thm_GlobalTheory_GermSpread_exists_isRegularFn_germ_eq
-- name    : GlobalTheory.GermSpread.exists_isRegularFn_germ_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:14:46.738642+00:00
-- url     : https://prove2.me/theorems/9925ade6-b856-52ec-91a2-fde00009debb
-- title:
--   Germ Spread: exists is Regular Fn germ eq
-- statement:
--   The Germ Spread construction uses the exists is Regular Fn germ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRegularGermRepresentative.lean#L63-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRegularGermRepresentative.lean#L63-L81

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_2e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolOfFiniteSurjective
import Definitions.hex_9d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularGermRepresentative
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.GermSpread

theorem GlobalTheory.GermSpread.exists_isRegularFn_germ_eq : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (z : Z.X) (a : Z.X.presheaf.stalk z), a ≠ 0 →
    ∃ (U : Z.X.Opens) (hz : z ∈ U) (f : Γ(Z.X, U)), (Z.X.presheaf.germ U z hz).hom f = a ∧ IsRegularFn f := by sorry
