-- Prove2me | Theorems.hex_98.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evLHom_apply_e8886810369e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evLHom_apply_e8886810369e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:23:06.196209+00:00
-- url     : https://prove2.me/theorems/985dbd18-6b39-521d-a66a-7452bbf6343a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev LHom apply e8886810369e: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev LHom apply e8886810369e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev LHom apply e8886810369e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev LHom apply e8886810369e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L101-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L101-L102

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evLHom_apply_e8886810369e {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0)
    (x : LocalizedModule T (MRingOver ℚ ι ⧸ KH.genIdeal y)) : evLHom hT x = evL y T x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«evLHom_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evLHom_apply_e8886810369e
