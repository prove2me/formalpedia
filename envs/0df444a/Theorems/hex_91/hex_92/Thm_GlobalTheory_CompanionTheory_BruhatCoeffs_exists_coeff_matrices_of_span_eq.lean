-- Prove2me | Theorems.hex_91.hex_92.Thm_GlobalTheory_CompanionTheory_BruhatCoeffs_exists_coeff_matrices_of_span_eq
-- name    : GlobalTheory.CompanionTheory.BruhatCoeffs.exists_coeff_matrices_of_span_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:33:35.769627+00:00
-- url     : https://prove2.me/theorems/9192474e-7ecc-53e0-ae45-56928e1b5914
-- title:
--   Bruhat Coeffs: exists coeff matrices of span eq
-- statement:
--   The Bruhat Coeffs construction uses the exists coeff matrices of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SameSpanTransferMatrices.lean#L9-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SameSpanTransferMatrices.lean#L9-L50

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_ba.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SameSpanTransferMatrices
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCoeffs

theorem GlobalTheory.CompanionTheory.BruhatCoeffs.exists_coeff_matrices_of_span_eq {K : Type} [Field K] {n r : ℕ}
    (C : Matrix (Fin n) (Fin n) K) (c : Matrix (Fin r) (Fin n) K)
    (hc : LinearIndependent K c)
    (hs : Submodule.span K (Set.range c) = Submodule.span K (Set.range C)) :
    ∃ (T : Matrix (Fin n) (Fin r) K) (L : Matrix (Fin r) (Fin n) K),
      C = T * c ∧ c = L * C ∧ L * T = 1 := by sorry
