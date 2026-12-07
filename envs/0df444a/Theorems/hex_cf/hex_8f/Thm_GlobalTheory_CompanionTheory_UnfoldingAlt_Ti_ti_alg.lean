-- Prove2me | Theorems.hex_cf.hex_8f.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_alg
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:26.147401+00:00
-- url     : https://prove2.me/theorems/cf8fb3a5-f6f3-563e-952a-a0e1fa98a7e6
-- title:
--   Ti: ti alg
-- statement:
--   The Ti construction uses the ti alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInvProperties.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInvProperties.lean#L36-L39

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.Ti

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_alg : (∀ (R : Type) [CommRing R] (n : ℕ) (g h : GL (Fin n) R), ti (g * h) = ti g * ti h ∧ ti (ti g) = g) ∧
  (∀ γ : GL (Fin 3) ℚ, ti (dia γ) = dia (ti γ)) ∧ (∀ γ : GL (Fin 2) ℚ, ti (dia2 γ) = dia2 (ti γ)) ∧
  Continuous (ti : G3 → G3) ∧ Continuous (ti : G2 → G2) := by sorry
