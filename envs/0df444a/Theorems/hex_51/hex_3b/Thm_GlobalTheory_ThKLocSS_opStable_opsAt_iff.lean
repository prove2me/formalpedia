-- Prove2me | Theorems.hex_51.hex_3b.Thm_GlobalTheory_ThKLocSS_opStable_opsAt_iff
-- name    : GlobalTheory.ThKLocSS.opStable_opsAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:17.206572+00:00
-- url     : https://prove2.me/theorems/513be968-ad89-5925-b17e-871bd0a6d570
-- title:
--   Th KLoc SS: op Stable ops At iff
-- statement:
--   The Th KLoc SS construction uses the op Stable ops At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeSocleOverOfSimple.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeSocleOverOfSimple.lean#L36-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKLocSS
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKLocSS.opStable_opsAt_iff {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (om : Rep σ Y W) (v : Pl F)
    (P : Submodule ℂ (Fn F n d)) :
    OpStable (opsAt om v) P ↔ ∀ h ∈ UAt σ W (evFin F v), ∀ Φ ∈ P, om (1, h) Φ ∈ P := by sorry
