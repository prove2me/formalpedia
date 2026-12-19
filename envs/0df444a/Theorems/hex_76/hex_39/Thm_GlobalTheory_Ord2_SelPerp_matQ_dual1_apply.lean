-- Prove2me | Theorems.hex_76.hex_39.Thm_GlobalTheory_Ord2_SelPerp_matQ_dual1_apply
-- name    : GlobalTheory.Ord2.SelPerp.matQ_dual1_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:30:41.322757+00:00
-- url     : https://prove2.me/theorems/76395a2a-fc0e-5004-821c-80888b33b0e6
-- title:
--   Sel Perp: mat Q dual1 apply
-- statement:
--   The Sel Perp construction uses the mat Q dual1 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlanePairingEquivariantTwistCartierDual.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlanePairingEquivariantTwistCartierDual.lean#L22-L32

import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlanePairingEquivariantTwistCartierDual
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_66.hex_40.Thm_GlobalTheory_NormSum_VacInt_eps_mem
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_Ord2_CupCob_dual_representation_integral
import Theorems.hex_7b.hex_b7.Thm_GlobalTheory_Ord2_CupCob_eps_mem
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SelPerp
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.Ord2.SelPerp.matQ_dual1_apply (c : Coef l) (n : ℕ) (W : R2 Ω l) (hint : ∀ s i j, mat W s i j ∈ c.O)
    (hdet : dt W ^ 2 = 1) (s : G ℚ Ω) (i j : Fin 2) :
    matQ c n (dual1 W) (CupCob.dual_representation_integral c W hdet hint) s i j =
      red c n ⟨eps l s, CupCob.eps_mem c s⟩ *
        (matQ c n W hint s 0 0 * matQ c n W hint s 1 1 - matQ c n W hint s 0 1 * matQ c n W hint s 1 0) *
        matQ c n W hint s i j := by sorry
