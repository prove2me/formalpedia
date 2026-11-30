-- Prove2me | Theorems.hex_b0.hex_c7.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_infGL_lev
-- name    : GlobalTheory.CompanionTheory.CTFin.CapStable.infGL_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:17:15.496223+00:00
-- url     : https://prove2.me/theorems/b0c7db61-13ed-54cb-ab77-3ff7c410d3e2
-- title:
--   Cap Stable: inf GL lev
-- statement:
--   The Cap Stable construction uses the inf GL lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliConstantTermVanishing.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliConstantTermVanishing.lean#L47-L51

import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapStable
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.CapStable.infGL_lev (y : GL (Fin r) (Cinf E) × GL (Fin s) (Cinf E)) :
    infGL E (r + s) (lev (Cinf E) r s y) = lev (Ad E) r s (infGL E r y.1, infGL E s y.2) := by sorry
