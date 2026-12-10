-- Prove2me | Theorems.hex_52.hex_c3.Thm_P2M_GlobalTheory_CompHS_charZero_stalk_Y__a6d41d5dc082
-- name    : P2M_GlobalTheory_CompHS_charZero_stalk_Y__a6d41d5dc082
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T15:04:55.259618+00:00
-- url     : https://prove2.me/theorems/52c3e3bd-c28a-530b-9f20-c719af1fd579
-- title:
--   P2 M Global Theory Comp HS char Zero stalk Y  a6d41d5dc082: P2 M Global Theory Comp HS char Zero stalk Y  a6d41d5dc082
-- statement:
--   The P2 M Global Theory Comp HS char Zero stalk Y  a6d41d5dc082 construction uses the P2 M Global Theory Comp HS char Zero stalk Y  a6d41d5dc082 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroStalkCompactFlagSpaceOverComponent.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroStalkCompactFlagSpaceOverComponent.lean#L13-L18

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_27.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroStalkCompactFlagSpaceOverComponent
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
open GlobalTheory GlobalTheory.CompHS

theorem P2M_GlobalTheory_CompHS_charZero_stalk_Y__a6d41d5dc082 : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} (TF : TorFlag Xo c) (Z : Comp Xo c) (y : Y₀ TF.X Z), CharZero ((Y₀ TF.X Z).presheaf.stalk y) := by sorry

alias «GlobalTheory».«CompHS».«charZero_stalk_Y₀» := P2M_GlobalTheory_CompHS_charZero_stalk_Y__a6d41d5dc082
