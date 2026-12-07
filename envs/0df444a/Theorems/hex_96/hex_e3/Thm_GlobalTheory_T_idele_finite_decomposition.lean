-- Prove2me | Theorems.hex_96.hex_e3.Thm_GlobalTheory_T_idele_finite_decomposition
-- name    : GlobalTheory.T.idele_finite_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:48:04.739024+00:00
-- url     : https://prove2.me/theorems/96e3c676-6134-5bba-80c6-6ea9febdd4a2
-- title:
--   T: idele finite decomposition
-- statement:
--   The T construction uses the idele finite decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleFiniteDecompositionStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleFiniteDecompositionStatement.lean#L15-L16

import Mathlib
import Definitions.hex_87.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleFiniteDecomposition
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_6f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleFiniteDecompositionStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idele_finite_decomposition : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (U : Subgroup (AE F E)ˣ), IsOpen (U : Set (AE F E)ˣ) → ∃ C : Finset (AE F E)ˣ, ∀ t : (AE F E)ˣ, ∃ γ : Eˣ, ∃ c ∈ C, ∃ a ∈ idelesInf F E, ∃ u ∈ U, u ∈ idelesFin F E ∧ t = Units.map (inclR (F := F) (AF F)).toMonoidHom γ * c * a * u := by sorry
