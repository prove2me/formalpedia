-- Prove2me | Theorems.hex_83.hex_d6.Thm_GlobalTheory_Mem_Top_ReW_exists_bound
-- name    : GlobalTheory.Mem.Top.ReW.exists_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:50:32.307634+00:00
-- url     : https://prove2.me/theorems/83d63249-7e62-53ac-9030-7071352d46d6
-- title:
--   Re W: exists bound
-- statement:
--   The Re W construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GensJAlgebraic.lean#L99-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GensJAlgebraic.lean#L99-L166

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeEqTotDeg
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColInJetsIn
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOk
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsEquiv
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmInverseHalfDifferentMulRelativeDifferent
import Definitions.hex_b4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GensJAlgebraic
import Theorems.hex_54.hex_19.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3comb_exists_bound
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_Mem_Chr_DetOrd_exists_bound
import Theorems.hex_00.hex_cd.Thm_GlobalTheory_Proof_boxSum_ne_zero_invariant_affineChange_exists_bound
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_UnitaryTheta_KerSum_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Formalism.L2.Col (qOf rowSG cAof cBof IsSel QE)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.ReW
open GlobalTheory.Mem.Col2.InEx

theorem GlobalTheory.Mem.Top.ReW.exists_bound : ∃ S : ∀ P : Pre, AmbIn P.host → Fr P → Set (HChar P.host.E) → Finset ℂ,
    (∀ P J g Ξ, ∀ z ∈ S P J g Ξ, IsAlgebraic ℚ z) ∧
    ∀ (B : Base) (X : PreX B.toPre) (f : Fr B.toPre) (T : TwDat B)
      (sel : HeightOneSpectrum (𝓞 B.fields.F) → HeightOneSpectrum (𝓞 B.fields.E)) (J : AmbIn B.host),
      (letI := B.host.cmStar; DiagSpaces B.sp) → (∀ u, (B.duStar u : ℝ) = duStarOf B.host (B.hcW u)) →
      StagesInhab.HasLetters B.toPre → Oriented X f.P → IsSel B.fields sel → J.Ok →
      (∀ z ∈ S B.toPre J f (T.set f), ∃ x : B.LL, B.embLL x = z) →
      ∃ I : ColIn B X, I.Ok ∧ TC.IsTw I ∧ I.JetsIn ∧ I.C = f ∧ I.S = avoid B.toPre ∧ Set.range I.xi = T.set f ∧
        I.sel = sel ∧ I.J = J ∧
        (∀ a P, ∃ z : B.LL, B.embLL z = (((I.xi a).val P : ℂˣ) : ℂ)) ∧
        (∀ a, ∀ P ∈ I.Q a, ∃ z : B.LL, IsPrimitiveRoot z (Nat.card (𝓞 B.fields.E ⧸ P.asIdeal))) ∧
        GlobalTheory.Mem.Per.FieldOK B.host B.embLL B.embE := by sorry
