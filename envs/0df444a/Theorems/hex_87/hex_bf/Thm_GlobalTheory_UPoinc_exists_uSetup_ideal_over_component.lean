-- Prove2me | Theorems.hex_87.hex_bf.Thm_GlobalTheory_UPoinc_exists_uSetup_ideal_over_component
-- name    : GlobalTheory.UPoinc.exists_uSetup_ideal_over_component
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T04:52:13.396285+00:00
-- url     : https://prove2.me/theorems/87bf42a7-2faf-5c77-812f-7670c1254b61
-- title:
--   UPoinc: exists u Setup ideal over component
-- statement:
--   The UPoinc construction uses the exists u Setup ideal over component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryThetaSetupIdealOverComponent.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryThetaSetupIdealOverComponent.lean#L17-L25

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUSetupProj
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointClosureEqOfIsClopen
import Definitions.hex_28.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastBis
import Definitions.hex_f6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryExistsNormalModelEffCartierAlongTraitsStatement
import Definitions.hex_47.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDescendingDivisorPowerStatement
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZRam
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryThetaSetupIdealOverComponent
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_ad.Thm_GlobalTheory_UnramSub_range
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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
open GlobalTheory.UPoinc
open GlobalTheory
open Classical

theorem GlobalTheory.UPoinc.exists_uSetup_ideal_over_component : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ φ : InvFun (𝓞 E), IsPolFan H.bar (min Dw.p Dw.q) φ → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (A : Set C.Z), IsClopen A → IsIrreducible A → (A ∩ Set.range C.i).Nonempty → ∃ (X₁ : USetup C) (ι : ℕ) (J₁ : X₁.M.Z.IdealSheafData), 1 ≤ ι ∧ Set.range X₁.π = A ∧ (∀ x ∈ J₁.support, X₁.π x ∉ Set.range C.i) ∧ UValThru Xo c C.i X₁.π Set.univ φ J₁ ι := by sorry
