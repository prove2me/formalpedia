-- Prove2me | Theorems.hex_79.hex_ba.Thm_GlobalTheory_Ord2_CupCob_om_key
-- name    : GlobalTheory.Ord2.CupCob.om_key
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:17:31.426483+00:00
-- url     : https://prove2.me/theorems/79bae339-2748-588a-88b5-a739168fa066
-- title:
--   Cup Cob: om key
-- statement:
--   The Cup Cob construction uses the om key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductCoboundaryMod.lean#L57-L60

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralPadicInt
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_1d.hex_bf.Thm_GlobalTheory_FormalLog_om_key
import Theorems.hex_8f.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_om_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CupCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.CupCob.om_key (W : R2 Ω l) (h : dt W ^ 2 = 1) (s : G ℚ Ω) (p q : Fin 2 → Qbar l) :
    om (mat W s *ᵥ p) (mat (dual1 W) s *ᵥ q) = eps l s * om p q := by sorry
