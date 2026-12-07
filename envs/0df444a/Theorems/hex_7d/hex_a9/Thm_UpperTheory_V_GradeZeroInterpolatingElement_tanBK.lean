-- Prove2me | Theorems.hex_7d.hex_a9.Thm_UpperTheory_V_GradeZeroInterpolatingElement_tanBK
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.tanBK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:22.314482+00:00
-- url     : https://prove2.me/theorems/7da998a6-432a-5353-9bbd-fcf71af01bf7
-- title:
--   Grade Zero Interpolating Element: tan BK
-- statement:
--   The Grade Zero Interpolating Element construction uses the tan BK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TbTriDiag.lean#L378-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TbTriDiag.lean#L378-L404

import Definitions.hex_49.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_66.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EptInt
import Definitions.hex_5e.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OrdLocal
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SplAdjUnit
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
import Definitions.hex_0f.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CrystallineTransferSurjection
import Definitions.hex_29.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_BkAbove
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_82.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaFacts
import Definitions.hex_d7.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobFree
import Definitions.hex_bc.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fCoef
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ae.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TbTriDiag
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.tanBK :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → Loc.LocalPublishedTheorems → ∀ r, D.EPt r → ∀ r' : G ℚ Ω →* M4 (DualNumber (PadicAlgCl l)), D.PtIn _ r' → (∀ g i j, (r' g i j).fst = r g i j) → (fun g => (Matrix.of fun i j => (r' g i j).snd) * r g⁻¹) ∈ Z1 (Loc.adGL r.toHomUnits) ∧ Af.IsBK l (Loc.adGL r.toHomUnits) (fun g => (Matrix.of fun i j => (r' g i j).snd) * r g⁻¹) ∧ ∀ g, (Matrix.of fun i j => (r' g i j).snd) * r g⁻¹ ∈ sp4 (PadicAlgCl l) := by sorry
