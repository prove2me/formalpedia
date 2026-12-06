-- Prove2me | Theorems.hex_65.hex_dd.Thm_GlobalTheory_ThKLocSS_exists_opStable_compl_of_socleOver_eq
-- name    : GlobalTheory.ThKLocSS.exists_opStable_compl_of_socleOver_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:32.756489+00:00
-- url     : https://prove2.me/theorems/65dd96f0-1059-5e26-bfa1-cf6d42dd36f4
-- title:
--   Th KLoc SS: exists op Stable compl of socle Over eq
-- statement:
--   The Th KLoc SS construction uses the exists op Stable compl of socle Over eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableComplementInSocle.lean#L23-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableComplementInSocle.lean#L23-L72

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle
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
open GlobalTheory GlobalTheory.ThKLocSS
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ThKLocSS.exists_opStable_compl_of_socleOver_eq (V : Type) [AddCommGroup V] [Module ℂ V] (T : Set (Module.End ℂ V))
    (N D P : Submodule ℂ V) (hND : N ≤ D) (hN : OpStable T N) (hsoc : socleOver T N D = D) (hNP : N ≤ P)
    (hPD : P ≤ D) (hP : OpStable T P) :
    ∃ C : Submodule ℂ V, C ≤ D ∧ OpStable T C ∧ P ⊔ C = D ∧ P ⊓ C = N := by sorry
