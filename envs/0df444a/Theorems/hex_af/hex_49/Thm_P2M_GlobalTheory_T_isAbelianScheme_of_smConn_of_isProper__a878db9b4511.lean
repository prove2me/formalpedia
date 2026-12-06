-- Prove2me | Theorems.hex_af.hex_49.Thm_P2M_GlobalTheory_T_isAbelianScheme_of_smConn_of_isProper__a878db9b4511
-- name    : P2M_GlobalTheory_T_isAbelianScheme_of_smConn_of_isProper__a878db9b4511
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:07:14.634166+00:00
-- url     : https://prove2.me/theorems/af495bb3-5de8-5eaf-95ba-33bbd708ad96
-- title:
--   P2 M Global Theory T is Abelian Scheme of sm Conn of is Proper  a878db9b4511: P2 M Global Theory T is Abelian Scheme of sm Conn of is Proper  a878db9b4511
-- statement:
--   The P2 M Global Theory T is Abelian Scheme of sm Conn of is Proper  a878db9b4511 construction uses the P2 M Global Theory T is Abelian Scheme of sm Conn of is Proper  a878db9b4511 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeOfSmConnOfIsProperStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeOfSmConnOfIsProperStatement.lean#L11-L12

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfSmConnOfIsProper
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfSmConnOfIsProperStatement
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isAbelianScheme_of_smConn_of_isProper__a878db9b4511 : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G], GlobalTheory.SS.SmConn G → IsProper G.hom → IsAbelianScheme G := by sorry

alias «GlobalTheory».«T».«isAbelianScheme_of_smConn_of_isProper'» := P2M_GlobalTheory_T_isAbelianScheme_of_smConn_of_isProper__a878db9b4511
