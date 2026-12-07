-- Prove2me | Theorems.hex_da.hex_1c.Thm_GlobalTheory_T_rational_mem_scaled_iff
-- name    : GlobalTheory.T.rational_mem_scaled_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:26:24.563133+00:00
-- url     : https://prove2.me/theorems/da1c2891-88e4-52aa-9257-e0a989121c54
-- title:
--   T: rational mem scaled iff
-- statement:
--   The T construction uses the rational mem scaled iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMemScaledIffStatement.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMemScaledIffStatement.lean#L19-L21

import Mathlib
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMemScaledIff
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Definitions.hex_92.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMemScaledIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_mem_scaled_iff : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F), a ≠ 0 →
    ∀ η : κ → F, ratFin F κ η ∈ scaledInt F κ a ↔ ∃ b : κ → 𝓞 F, η = fun i => a * (b i : F) := by sorry
