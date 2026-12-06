-- Prove2me | Theorems.hex_c6.hex_a8.Thm_GlobalTheory_CompanionTheory_HeckeEigenspaces_hecke_eigenfunctions_closed
-- name    : GlobalTheory.CompanionTheory.HeckeEigenspaces.hecke_eigenfunctions_closed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:53:32.788461+00:00
-- url     : https://prove2.me/theorems/c6a82796-493e-5fd3-b412-3fbcfb6994a4
-- title:
--   Hecke Eigenspaces: hecke eigenfunctions closed
-- statement:
--   The Hecke Eigenspaces construction uses the hecke eigenfunctions closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeEigenfunctionsClosed.lean#L36-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeEigenfunctionsClosed.lean#L36-L75

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_7d.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenfunctionsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.LFun Formalism.UG Formalism.L2.Host PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeEigenspaces
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.HeckeEigenspaces.hecke_eigenfunctions_closed : G0 → G2c := by sorry
