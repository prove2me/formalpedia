-- Prove2me | Theorems.hex_48.hex_cf.Thm_UpperTheory_TNZ_ScalarInertia_iso_tensor
-- name    : UpperTheory.TNZ.ScalarInertia.iso_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:24:43.227188+00:00
-- url     : https://prove2.me/theorems/48cf5d9a-eb88-5b50-a6a5-041312f0d3e5
-- title:
--   Scalar Inertia: iso tensor
-- statement:
--   The Scalar Inertia construction uses the iso tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ScalarInertia.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ScalarInertia.lean#L41-L56

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_6e.hex_b0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarInertia
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_DRFil_Adapted_tensor
import Theorems.hex_e2.hex_31.Thm_GlobalTheory_DRFil_Spans_tensor
import Theorems.hex_95.hex_61.Thm_GlobalTheory_DRFil_TensInj_tensor
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.ScalarInertia
variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable [IsAlgClosure E Ω]

theorem UpperTheory.TNZ.ScalarInertia.iso_tensor {n : ℕ} (a : WDRep h (Fin n → ℂ)) (ψ : Weil h →* ℂˣ) (hψ : IsSmooth ψ) (hN : a.N = 0) :
    ((a.twist ψ⁻¹ (isSmooth_inv hψ)).tensor
      (WDRep.ofChars h (ι := Fin 1) (fun _ => ψ) fun _ => hψ)).Iso a := by sorry
