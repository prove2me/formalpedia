-- Prove2me | Theorems.hex_5a.hex_43.Thm_GlobalTheory_CompanionTheory_ZFin_commute_gelfA
-- name    : GlobalTheory.CompanionTheory.ZFin.commute_gelfA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:47.008679+00:00
-- url     : https://prove2.me/theorems/5a431ae9-9d08-50d3-9aa5-9e812fa64f61
-- title:
--   ZFin: commute gelf A
-- statement:
--   The ZFin construction uses the commute gelf A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/StandardThreeBlockIndex.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/StandardThreeBlockIndex.lean#L122-L126

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_37.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfAMemAdjoinLow
import Definitions.hex_99.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_StandardThreeBlockIndex
import Theorems.hex_84.hex_b3.Thm_GlobalTheory_SmoothForms_commute_gelfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZFin
open GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate GlobalTheory.SmoothForms
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem GlobalTheory.CompanionTheory.ZFin.commute_gelfA (hθ : IsInfFam θ) (τ τ' : D.what₂.Tau) (k k' : ℕ) :
    Commute (gelfA (unitOp hθ V τ) k) (gelfA (unitOp hθ V τ') k') := by sorry
