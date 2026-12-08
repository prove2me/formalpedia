-- Prove2me | Theorems.hex_bb.hex_85.Thm_GlobalTheory_KAvg_exists_height
-- name    : GlobalTheory.KAvg.exists_height
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:17:07.046545+00:00
-- url     : https://prove2.me/theorems/bb854f93-e813-5d30-bc69-22e8ade67615
-- title:
--   KAvg: exists height
-- statement:
--   The KAvg construction uses the exists height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFunctionStabilizerIntegral.lean#L165-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFunctionStabilizerIntegral.lean#L165-L201

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleTop
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplit
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegral
import Theorems.hex_01.hex_9c.Thm_GlobalTheory_SubspaceHeight_exists_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KAvg
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.KAvg.exists_height {x : Fin n → E} {i : Fin n} (hxi : x i ≠ 0) (K : Subgroup (UA σ J)) (hK : IsCompact (K : Set (UA σ J)))
    (hP : IsClosed (GlobalTheory.IwLine.lineStab σ J x : Set (UA σ J)))
    (hdec : ∀ g, ∃ p ∈ GlobalTheory.IwLine.lineStab σ J x, ∃ k ∈ K, g = p * k) :
    ∃ h : UA σ J → ℝ≥0, Continuous h ∧ (∀ k ∈ K, h k = 1) ∧
      ∀ (p g : UA σ J) (l : (AE F E)ˣ), mat p *ᵥ incV F x = l.1 • incV F x → h (p * g) = absE F E l * h g := by sorry
