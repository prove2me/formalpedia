-- Prove2me | Theorems.hex_58.hex_6f.Thm_UpperTheory_V_Pa_B2_epsPrimeEtaMatrix_mul_algebraMap_matrix
-- name    : UpperTheory.V.Pa.B2.epsPrimeEtaMatrix_mul_algebraMap_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:13.989133+00:00
-- url     : https://prove2.me/theorems/586f480b-46c3-5c06-a4c5-a1ae216fba87
-- title:
--   B2: eps Prime Eta Matrix mul algebra Map matrix
-- statement:
--   The B2 construction uses the eps Prime Eta Matrix mul algebra Map matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L74-L77

import Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
import Definitions.hex_80.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslDD
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.B2
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n : ℕ}

theorem UpperTheory.V.Pa.B2.epsPrimeEtaMatrix_mul_algebraMap_matrix (M : Matrix (Fin n) (Fin n) A) (P : Fin g → Matrix (Fin n) (Fin n) X) (Z) :
    mk2 P Z * M.map (algebraMap A (DD X g)) =
      mk2 (fun j => P j * M.map (algebraMap A X)) (Z * M.map (algebraMap A X)) := by sorry
