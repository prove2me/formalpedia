-- Prove2me | Theorems.hex_98.hex_c9.Thm_GlobalTheory_CompanionTheory_ContUniv_ev_powSum
-- name    : GlobalTheory.CompanionTheory.ContUniv.ev_powSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:08.944479+00:00
-- url     : https://prove2.me/theorems/98c9b17f-028a-5fc0-9623-00d8446b6596
-- title:
--   Cont Univ: ev pow Sum
-- statement:
--   The Cont Univ construction uses the ev pow Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSum.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSum.lean#L49-L54

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_da.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.ContUniv.ev_powSum (A : PAlg l) (u : (A.cont ℤ_[l]).A) (N : ℕ) (z : ℤ_[l]) :
    Hom.f (A.evCont z) (powSum A u N) = Hom.f (A.evCont z) u ^ (PadicInt.toZModPow N z).val := by sorry
