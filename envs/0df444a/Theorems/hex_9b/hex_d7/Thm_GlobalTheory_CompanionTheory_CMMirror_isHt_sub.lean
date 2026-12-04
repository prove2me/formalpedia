-- Prove2me | Theorems.hex_9b.hex_d7.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_sub
-- name    : GlobalTheory.CompanionTheory.CMMirror.isHt_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:05.428517+00:00
-- url     : https://prove2.me/theorems/9bd77bbb-247a-5b37-b84a-92764c33b29a
-- title:
--   CMMirror: is Ht sub
-- statement:
--   The CMMirror construction uses the is Ht sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L202-L210

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl

theorem GlobalTheory.CompanionTheory.CMMirror.isHt_sub {G : Type} [Group G] [TopologicalSpace G] {Γ K P : Subgroup G} {a b : G → ℝ} (h1 : IsHt Γ K P a)
    (h2 : IsHt Γ K ⊤ b) : IsHt Γ K P fun g => a g - b g := by sorry
