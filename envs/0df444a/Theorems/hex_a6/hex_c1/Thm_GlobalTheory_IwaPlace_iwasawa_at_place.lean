-- Prove2me | Theorems.hex_a6.hex_c1.Thm_GlobalTheory_IwaPlace_iwasawa_at_place
-- name    : GlobalTheory.IwaPlace.iwasawa_at_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:13:47.744593+00:00
-- url     : https://prove2.me/theorems/a6c13a4f-b2cf-59d2-90eb-bc3a777dc66d
-- title:
--   Iwa Place: iwasawa at place
-- statement:
--   The Iwa Place construction uses the iwasawa at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDecompositionSelfDualWittSplitAtPlace.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDecompositionSelfDualWittSplitAtPlace.lean#L34-L39

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_8e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagStabilizerEqUnipotentTorusLeviAtPlaceStatement
import Definitions.hex_0a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletionStatement
import Definitions.hex_81.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticesSingleOrbitTamePlaceStatement
import Definitions.hex_a8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFlagStabiliserMoveLatticeSplitWittStatement
import Definitions.hex_ad.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionSelfDualWittSplitAtPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
open GlobalTheory GlobalTheory.IwaPlace
variable {D : D7}

theorem GlobalTheory.IwaPlace.iwasawa_at_place : ∀ (D : D7) (S S₀ : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (L : Lat S) (L₀ : Lat S₀) (v : Pl D), Tame D v → IsSelfDualC S L → IsSelfDualC S₀ L₀ → MonoAt d L L₀ v → ∀ h ∈ grpAt S (· = v), ∃ n ∈ flagN d, n ∈ grpAt S (· = v) ∧ ∃ t : GL (Fin ρ) (AE D), (∀ i j, i ≠ j → t.1 i j = 0) ∧ d.levi t ∈ grpAt S (· = v) ∧ ∃ γ ∈ grpAt S₀ (· = v), ∃ κ, InK S L (· = v) κ ∧ h = n * d.levi t * d.emb0 γ * κ := by sorry
