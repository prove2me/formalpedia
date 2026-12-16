-- Prove2me | Theorems.hex_a8.hex_10.Thm_P2M_GlobalTheory_UPoinc_USetup_pulled_u__ca7e19295d2e
-- name    : P2M_GlobalTheory_UPoinc_USetup_pulled_u__ca7e19295d2e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:46.297613+00:00
-- url     : https://prove2.me/theorems/a810c6e6-c9fc-5949-848b-d4829c1dca5a
-- title:
--   P2 M Global Theory UPoinc USetup pulled u  ca7e19295d2e: P2 M Global Theory UPoinc USetup pulled u  ca7e19295d2e
-- statement:
--   The P2 M Global Theory UPoinc USetup pulled u  ca7e19295d2e construction uses the P2 M Global Theory UPoinc USetup pulled u  ca7e19295d2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRatPointOfFiniteType.lean#L471-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRatPointOfFiniteType.lean#L471-L472

import Mathlib
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
attribute [instance] UTrait.ring UTrait.dom UTrait.loc
attribute [instance] UCompact.ring
attribute [instance] USetup.ring USetup.field USetup.alg USetup.ar
variable {Xo : Moduli D l} {c : Coeff l} {C : UCompact Xo c} (X₁ : USetup C)

theorem P2M_GlobalTheory_UPoinc_USetup_pulled_u__ca7e19295d2e : UOver Xo c X₁.ρ.P X₁.S.R.val.toRingHom X₁.uΩ := by sorry

alias «GlobalTheory».«UPoinc».«USetup».«pulled_uΩ» := P2M_GlobalTheory_UPoinc_USetup_pulled_u__ca7e19295d2e
