-- Prove2me | Theorems.hex_60.hex_58.Thm_GlobalTheory_ArchDecay_om_bound_arch
-- name    : GlobalTheory.ArchDecay.om_bound_arch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:50.705487+00:00
-- url     : https://prove2.me/theorems/605835e1-59d2-5501-bd56-25461261fcd5
-- title:
--   Arch Decay: om bound arch
-- statement:
--   The Arch Decay construction uses the om bound arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationPointwiseArchimedeanDecayBound.lean#L46-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationPointwiseArchimedeanDecayBound.lean#L46-L124

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_18.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepFinitePeriodicityPolynomialHeightStatement
import Definitions.hex_5a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordActionSquareIntegrableBoundStatement
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundPeriodicSchwartzStatement
import Definitions.hex_31.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddNormPowLeSumLinearFormPowStatement
import Definitions.hex_43.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanDecayOperatorApplyMemAdelicSchwartzStatement
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay

theorem GlobalTheory.ArchDecay.om_bound_arch : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ Φ ∈ schA F (Fin n × Fin d), ∀ N : ℕ, ∃ (C : ℝ) (k : ℕ), ∀ g h (x : Fin n × Fin d → AF F),
    ‖om (g, h) Φ x‖ * (1 + ‖fun i => evI F (x i)‖) ^ N ≤ C * ((ht g : ℝ) * ht h) ^ k := by sorry
