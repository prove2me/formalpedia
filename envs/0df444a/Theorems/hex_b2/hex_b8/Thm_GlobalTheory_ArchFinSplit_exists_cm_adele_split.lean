-- Prove2me | Theorems.hex_b2.hex_b8.Thm_GlobalTheory_ArchFinSplit_exists_cm_adele_split
-- name    : GlobalTheory.ArchFinSplit.exists_cm_adele_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:32.769509+00:00
-- url     : https://prove2.me/theorems/b2b8c22c-6d3b-5b47-b63f-d2e6801db180
-- title:
--   Arch Fin Split: exists cm adele split
-- statement:
--   The Arch Fin Split construction uses the exists cm adele split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleRingInfiniteFiniteSplit.lean#L14-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleRingInfiniteFiniteSplit.lean#L14-L60

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanPairNegativeSymplecticPairing
import Definitions.hex_0f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmArchimedeanSplitBijectiveStatement
import Definitions.hex_fe.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleArchimedeanInclusionContinuousStatement
import Definitions.hex_35.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleIntegersScaleSmallStatement
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleRingInfiniteFiniteSplit
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ArchFinSplit

theorem GlobalTheory.ArchFinSplit.exists_cm_adele_split : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E), IsCMExt F E σ → ∃ Φ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] Formalism.MainNotions.S.Af F), (∀ x : E, Φ (inclR (F := F) (AF F) x) = (fun w => (B.emb w).1 x, Formalism.UG.inclE (F := F) (Formalism.MainNotions.S.Af F) x)) ∧ (∀ z w, (Φ z).1 w = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piInf (B.emb w) z) ∧ (∀ z, Φ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA σ z) = (fun w => star ((Φ z).1 w), Formalism.UG.sigR σ (Formalism.MainNotions.S.Af F) (Φ z).2)) ∧ (∀ (u : AF F) z, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F u = 0 → (Φ z).2 = 0 → u • z = 0) ∧ (∀ (u : AF F) z, u.2 = 0 → (Φ z).1 = 0 → u • z = 0) ∧ Continuous (fun c : InfinitePlace F → ℂ => Φ.symm (c, 0)) ∧ ∀ U ∈ nhds (0 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E), ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ Formalism.MainNotions.S.IntAf F E, Φ.symm (0, (N : E ⊗[F] Formalism.MainNotions.S.Af F) * y) ∈ U := by sorry
