-- Prove2me | Theorems.hex_aa.hex_c6.Thm_P2M_GlobalTheory_Mum_Ext___b_3624968af7bf
-- name    : P2M_GlobalTheory_Mum_Ext___b_3624968af7bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:21:50.483826+00:00
-- url     : https://prove2.me/theorems/aac6db8f-3e35-5be0-b066-25f0d404a119
-- title:
--   P2 M Global Theory Mum Ext   b 3624968af7bf: P2 M Global Theory Mum Ext   b 3624968af7bf
-- statement:
--   The P2 M Global Theory Mum Ext   b 3624968af7bf construction uses the P2 M Global Theory Mum Ext   b 3624968af7bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionSmoothAffineSurjectiveFourierTerms.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionSmoothAffineSurjectiveFourierTerms.lean#L21-L23

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_23.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionPullbackThetaValue
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
import Definitions.hex_01.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionSmoothAffineSurjectiveFourierTerms
import Theorems.hex_a1.hex_4e.Thm_P2M_GlobalTheory_RayEv_Ray___b_1d691a980158
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Ext
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht GlobalTheory.TorusModel GlobalTheory.TorusExt GlobalTheory.Serre GlobalTheory.RayEv Formalism.L2.Pj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} (Y : Ext D)

theorem P2M_GlobalTheory_Mum_Ext___b_3624968af7bf {T : Over (Sp R)} (x : T ⟶ Y.H) : (Y.Φ T x).b = x ≫ Y.q := by sorry

alias «GlobalTheory».«Mum».«Ext».«Φ_b» := P2M_GlobalTheory_Mum_Ext___b_3624968af7bf
