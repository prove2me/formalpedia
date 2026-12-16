-- Prove2me | Theorems.hex_70.hex_6b.Thm_GlobalTheory_Mum_OriginSec_formEq_zero
-- name    : GlobalTheory.Mum.OriginSec.formEq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:33:51.153062+00:00
-- url     : https://prove2.me/theorems/706bbdca-993f-5169-828f-13966f434096
-- title:
--   Origin Sec: form Eq zero
-- statement:
--   The Origin Sec construction uses the form Eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightZeroSectionNonzeroAtOrigin.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightZeroSectionNonzeroAtOrigin.lean#L32-L42

import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecSuccOfRelAmple
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_51.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightZeroSectionNonzeroAtOrigin
import Theorems.hex_8a.hex_8b.Thm_GlobalTheory_ExpansionValueZero_formEq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.OriginSec

theorem GlobalTheory.Mum.OriginSec.formEq_zero {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (k : ℕ) :
    FormEq (K := Fin 1) (fun _ => 𝟙 D.P.A.left) (fun _ => (k : ℤ)) (D.famφB 0) (DegPre.famε k) := by sorry
