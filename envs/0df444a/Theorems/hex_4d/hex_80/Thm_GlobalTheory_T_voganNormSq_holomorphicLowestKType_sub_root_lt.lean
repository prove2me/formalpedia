-- Prove2me | Theorems.hex_4d.hex_80.Thm_GlobalTheory_T_voganNormSq_holomorphicLowestKType_sub_root_lt
-- name    : GlobalTheory.T.voganNormSq_holomorphicLowestKType_sub_root_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:39:24.132553+00:00
-- url     : https://prove2.me/theorems/4d80bcd6-1ea7-5cf9-b4d7-af2984fa8565
-- title:
--   T: vogan Norm Sq holomorphic Lowest KType sub root lt
-- statement:
--   The T construction uses the vogan Norm Sq holomorphic Lowest KType sub root lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VoganNormSqHolomorphicLowestKTypeSubRootLtStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VoganNormSqHolomorphicLowestKTypeSubRootLtStatement.lean#L8-L9

import Mathlib
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLt
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.voganNormSq_holomorphicLowestKType_sub_root_lt : ∀ (n p : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), Formalism.QuantumDeterminants.IsHCParam lam → (∀ a, ε a = decide ((a : ℕ) < p)) → ∀ a c : Fin n, ε a = true → ε c = false → vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam - Formalism.REAL.root a c) < vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam) := by sorry
