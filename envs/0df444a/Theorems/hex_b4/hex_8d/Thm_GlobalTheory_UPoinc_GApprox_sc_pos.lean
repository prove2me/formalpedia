-- Prove2me | Theorems.hex_b4.hex_8d.Thm_GlobalTheory_UPoinc_GApprox_sc_pos
-- name    : GlobalTheory.UPoinc.GApprox.sc_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:34:53.777301+00:00
-- url     : https://prove2.me/theorems/b48dd769-f927-56c2-8c27-4fbffc151c57
-- title:
--   GApprox: sc pos
-- statement:
--   The GApprox construction uses the sc pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryApproxPoincareSeries.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryApproxPoincareSeries.lean#L27-L45

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryThetaSystemClassicalTraitsClosedPoiStatement
import Definitions.hex_96.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassicalTraitsFourierTermsAllLevelsStatement
import Definitions.hex_cd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongModOfSpan
import Definitions.hex_b5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportingTupleSmoothConeCmFieldStatement
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModule
import Definitions.hex_80.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqLeOfForallNonneg
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_3f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryApproxPoincareSeries
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos
import Theorems.hex_21.hex_04.Thm_GlobalTheory_UPoinc_PerBound_sc_pos
import Theorems.hex_c2.hex_bd.Thm_GlobalTheory_UPoinc_ShortBound_sc_pos
import Theorems.hex_70.hex_0f.Thm_GlobalTheory_UPoinc_ULabUniq_sc_pos
import Theorems.hex_64.hex_b9.Thm_GlobalTheory_UPoinc_USum_sc_pos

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
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.GApprox
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {C : UCompact Xo c}

theorem GlobalTheory.UPoinc.GApprox.sc_pos {X₁ : USetup C} {p : ℕ} [Fact p.Prime] {z₁ : X₁.M.Z} (t : UCTrait X₁ p z₁) : 0 < t.sc := by sorry
