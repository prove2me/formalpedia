-- Prove2me | Theorems.hex_53.hex_9c.Thm_GlobalTheory_T_unipotent_radical_of_gamma_stabilizer
-- name    : GlobalTheory.T.unipotent_radical_of_gamma_stabilizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:13.501436+00:00
-- url     : https://prove2.me/theorems/539cbd32-ce68-529b-900b-0eab9c135a8d
-- title:
--   T: unipotent radical of gamma stabilizer
-- statement:
--   The T construction uses the unipotent radical of gamma stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalOfGammaStabilizerStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalOfGammaStabilizerStatement.lean#L10-L15

import Mathlib
import Definitions.hex_61.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizer
import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotent_radical_of_gamma_stabilizer : ∀ (R : Type) [Field R] (m n : ℕ) (e : GlobalTheory.SplitCoord.Ix m ≃ Fin n) (K : GL (Fin m) R) (N N' : GL (Fin n) R),
    N ∈ GlobalTheory.SmGL.unipRad R e →
    (N : Matrix (Fin n) (Fin n) R)ᵀ * GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) * (N' : Matrix (Fin n) (Fin n) R) =
      GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) →
    N' ∈ GlobalTheory.SmGL.unipRad R e := by sorry
