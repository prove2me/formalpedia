-- Prove2me | Theorems.hex_67.hex_b8.Thm_GlobalTheory_HermConstLift_conj_mem_UAt
-- name    : GlobalTheory.HermConstLift.conj_mem_UAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:34:15.421292+00:00
-- url     : https://prove2.me/theorems/67b8a5d6-ac4c-5926-9bc8-fa1a138b6f7c
-- title:
--   Herm Const Lift: conj mem UAt
-- statement:
--   The Herm Const Lift construction uses the conj mem UAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicInvariantSplitPlacesConst.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicInvariantSplitPlacesConst.lean#L20-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationDetOneStatement
import Definitions.hex_99.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBisStatement
import Definitions.hex_8d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleDotMulVecSingle
import Definitions.hex_a2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterSplitPlaces
import Definitions.hex_95.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicInvariantSplitPlacesConst
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_BigNZ_conj_mem_UAt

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
open GlobalTheory GlobalTheory.HermConstLift

theorem GlobalTheory.HermConstLift.conj_mem_UAt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n : ℕ} {V : Spc F E n} {R : Type} [Zero R] {ev : AF F → R} {k : UA σ V.J} (hk : k ∈ UAt σ V ev) (g : UA σ V.J) :
    g⁻¹ * k * g ∈ UAt σ V ev := by sorry
