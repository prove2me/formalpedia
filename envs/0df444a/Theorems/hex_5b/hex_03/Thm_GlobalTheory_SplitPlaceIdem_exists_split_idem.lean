-- Prove2me | Theorems.hex_5b.hex_03.Thm_GlobalTheory_SplitPlaceIdem_exists_split_idem
-- name    : GlobalTheory.SplitPlaceIdem.exists_split_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:43:21.896117+00:00
-- url     : https://prove2.me/theorems/5b03bcea-1975-5e70-a111-8ce1be22929d
-- title:
--   Split Place Idem: exists split idem
-- statement:
--   The Split Place Idem construction uses the exists split idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceIdempotentLattice.lean#L144-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceIdempotentLattice.lean#L144-L200

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_46.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceIdempotentLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitPlaceIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitPlaceIdem.exists_split_idem : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (v : Pl F), Formalism.MainNotions.SchurIrreducible.IsSplit (E := E) v →
    ∃ (e : AF F) (θ : AE F E), At (evFin F v) e ∧ evFin F v e = 1 ∧ e * e = e ∧ θ * θ = θ ∧ θ * cA σ θ = 0 ∧
      θ + cA σ θ = algebraMap (AF F) (AE F E) e ∧
      ∀ {d : ℕ} (W : Spc F E d), ∀ z ∈ GlobalTheory.InertSph.latAt W v, θ • z ∈ GlobalTheory.InertSph.latAt W v ∧ cA σ θ • z ∈ GlobalTheory.InertSph.latAt W v := by sorry
