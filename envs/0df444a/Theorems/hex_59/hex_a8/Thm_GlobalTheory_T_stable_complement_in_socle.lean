-- Prove2me | Theorems.hex_59.hex_a8.Thm_GlobalTheory_T_stable_complement_in_socle
-- name    : GlobalTheory.T.stable_complement_in_socle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:00:33.770914+00:00
-- url     : https://prove2.me/theorems/59a889e7-acbb-515a-9025-b1010e8c7996
-- title:
--   T: stable complement in socle
-- statement:
--   The T construction uses the stable complement in socle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableComplementInSocleStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableComplementInSocleStatement.lean#L11-L12

import Mathlib
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stable_complement_in_socle : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Set (Module.End ℂ V)) (N D P : Submodule ℂ V), N ≤ D → GlobalTheory.ThKLocSS.OpStable T N → GlobalTheory.ThKLocSS.socleOver T N D = D → N ≤ P → P ≤ D → GlobalTheory.ThKLocSS.OpStable T P → ∃ C : Submodule ℂ V, C ≤ D ∧ GlobalTheory.ThKLocSS.OpStable T C ∧ P ⊔ C = D ∧ P ⊓ C = N := by sorry
