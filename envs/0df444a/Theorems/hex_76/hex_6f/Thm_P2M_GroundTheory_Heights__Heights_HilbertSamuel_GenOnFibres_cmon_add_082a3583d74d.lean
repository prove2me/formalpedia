-- Prove2me | Theorems.hex_76.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_add_082a3583d74d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_add_082a3583d74d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:06:41.266836+00:00
-- url     : https://prove2.me/theorems/766ffeb5-6ad5-55ee-8697-683ecf10c083
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon add 082a3583d74d: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon add 082a3583d74d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon add 082a3583d74d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres cmon add 082a3583d74d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L102-L103

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_add_082a3583d74d (c : ∀ k, ι k) (e f : K → ℕ) : cmon c (e + f) = cmon c e * cmon c f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«cmon_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_add_082a3583d74d
