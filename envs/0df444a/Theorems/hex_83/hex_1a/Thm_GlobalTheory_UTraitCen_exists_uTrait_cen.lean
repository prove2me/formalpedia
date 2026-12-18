-- Prove2me | Theorems.hex_83.hex_1a.Thm_GlobalTheory_UTraitCen_exists_uTrait_cen
-- name    : GlobalTheory.UTraitCen.exists_uTrait_cen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:08:32.85535+00:00
-- url     : https://prove2.me/theorems/831a24e5-9116-587b-baad-274ecbb6f907
-- title:
--   UTrait Cen: exists u Trait cen
-- statement:
--   The UTrait Cen construction uses the exists u Trait cen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitCentredClosedPoint.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitCentredClosedPoint.lean#L18-L47

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianRingStalk
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPoint
import Definitions.hex_bf.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitCentredClosedPoint
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_de.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_IsUnifBase_out
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.UTraitCen

theorem GlobalTheory.UTraitCen.exists_uTrait_cen : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (X₁ : USetup C)
    (M : RatModel X₁.o₁ X₁.Ω₁) (U₀ : M.Z.Opens) (EE : M.Lat X₁.S.J) (out : ZHOut X₁.ρ M U₀ EE), X₁.S.admitted M U₀ →
    ∀ x : M.Z, IsClosed ({x} : Set M.Z) → ∃ (T : UTrait Xo c) (ξ : Sp T.V ⟶ M.Z),
      (∃ ξ₀ : Sp (FractionRing T.V) ⟶ U₀.toScheme, ξ₀ ≫ U₀.ι = jK T.V ≫ ξ ∧ X₁.Lies (ξ₀ ≫ out.u₀) T.y) ∧
        ξ (IsLocalRing.closedPoint T.V) = x := by sorry
