-- Prove2me | Theorems.hex_96.hex_8e.Thm_P2M_GlobalTheory_UPoinc_GSetup_map_unitOn__2d05c5645d81
-- name    : P2M_GlobalTheory_UPoinc_GSetup_map_unitOn__2d05c5645d81
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:33:07.384251+00:00
-- url     : https://prove2.me/theorems/968e73aa-2f12-5020-93d2-7aec2f04011a
-- title:
--   P2 M Global Theory UPoinc GSetup map unit On  2d05c5645d81: P2 M Global Theory UPoinc GSetup map unit On  2d05c5645d81
-- statement:
--   The P2 M Global Theory UPoinc GSetup map unit On  2d05c5645d81 construction uses the P2 M Global Theory UPoinc GSetup map unit On  2d05c5645d81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSysUOver.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSysUOver.lean#L152-L154

import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelNormalisationDedekind
import Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAfterFiniteExtensionBase
import Definitions.hex_a6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemSpreadOfLevelFractionField
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymplecticLevelBaseChangePolarisedAbelian
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.GSetup

theorem P2M_GlobalTheory_UPoinc_GSetup_map_unitOn__2d05c5645d81 {A B : Type} [CommRing A] [CommRing B] (β : A →+* B) (c : Aˣ) :
    (spMap β).appTop.hom (unitOn c : Γ(Sp A, ⊤)) = (unitOn (Units.map β.toMonoidHom c) : Γ(Sp B, ⊤)) := by sorry

alias «GlobalTheory».«UPoinc».«GSetup».«map_unitOn'» := P2M_GlobalTheory_UPoinc_GSetup_map_unitOn__2d05c5645d81
