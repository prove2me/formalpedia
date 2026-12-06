-- Prove2me | Theorems.hex_88.hex_87.Thm_GlobalTheory_RealHeight_heightConv_real
-- name    : GlobalTheory.RealHeight.heightConv_real
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:21:03.194882+00:00
-- url     : https://prove2.me/theorems/8887a723-f584-52b4-b457-74176bf554f6
-- title:
--   Real Height: height Conv real
-- statement:
--   The Real Height construction uses the height Conv real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeightConvReal.lean#L18-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeightConvReal.lean#L18-L67

import Mathlib
import Definitions.hex_8a.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalMajorantConvergence
import Definitions.hex_e5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RealDoublingNormStatement
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixEntryNormSumUpperRightBlockElementPLe
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_86.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIsoStatement
import Definitions.hex_a5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrixStatement
import Definitions.hex_7f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CartanOffBlockSubmatrixStatement
import Definitions.hex_2a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightConvReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.LocalMajorantConvergence
noncomputable section
open GlobalTheory GlobalTheory.RealHeight

theorem GlobalTheory.RealHeight.heightConv_real : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (w : InfinitePlace F) (b : GL (Fin n) (w.Completion ⊗[F] E)), IsMajorantAt σ J w b → ∀ m : Measure (GArch σ J w), m.IsHaarMeasure → ∀ s : ℝ, (n : ℝ) / 2 - 1 < s → HeightConv σ (rfl : dblGram finSumFinEquiv J = _) (absEw F E w) (KArch σ (dblGram finSumFinEquiv J) w b) m s := by sorry
