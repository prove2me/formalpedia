-- Prove2me | Theorems.hex_6f.hex_4e.Thm_GlobalTheory_Mum_TensTor_comp_nsmul
-- name    : GlobalTheory.Mum.TensTor.comp_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:26:18.639841+00:00
-- url     : https://prove2.me/theorems/6f4e5576-0ab5-52fe-ae9c-4b6029adcfcd
-- title:
--   Tens Tor: comp nsmul
-- statement:
--   The Tens Tor construction uses the comp nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorTorsionPointEquivIffComponentsEquiv.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorTorsionPointEquivIffComponentsEquiv.lean#L23-L30

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_ed.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataValuesFactsStatement
import Definitions.hex_8a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorusValueCorrespondenceMulStatement
import Definitions.hex_ab.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorusValueCorrespondencePeriodStatement
import Definitions.hex_e8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorusValueCorrespondenceUniquePointStatement
import Definitions.hex_94.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorusValueCorrespondenceUniqueComponentsStatement
import Definitions.hex_66.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionPointEquivIffComponentsEquiv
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
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor

theorem GlobalTheory.Mum.TensTor.comp_nsmul {F : Type} [Field F] {N N' : NumD F} {r : ℕ} {e : N'.X → Fin r → N.X}
    (he : ∀ χ χ' i, e (χ + χ') i = e χ i + e χ' i) (k : ℕ) (z : N'.X) (i : Fin r) : e (k • z) i = k • e z i := by sorry
