-- Prove2me | Theorems.hex_d0.hex_27.Thm_GlobalTheory_ThKLocSS_le_socleOver
-- name    : GlobalTheory.ThKLocSS.le_socleOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:01.097973+00:00
-- url     : https://prove2.me/theorems/d0277e0b-5e68-582b-8bd8-fbbcb8c592ab
-- title:
--   Th KLoc SS: le socle Over
-- statement:
--   The Th KLoc SS construction uses the le socle Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeSocleOverOfSimple.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeSocleOverOfSimple.lean#L22-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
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

theorem GlobalTheory.ThKLocSS.le_socleOver (T : Set (Module.End ℂ V)) (N D : Submodule ℂ V) : N ≤ socleOver T N D := by sorry
