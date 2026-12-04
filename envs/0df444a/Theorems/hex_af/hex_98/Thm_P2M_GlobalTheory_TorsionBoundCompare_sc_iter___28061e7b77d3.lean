-- Prove2me | Theorems.hex_af.hex_98.Thm_P2M_GlobalTheory_TorsionBoundCompare_sc_iter___28061e7b77d3
-- name    : P2M_GlobalTheory_TorsionBoundCompare_sc_iter___28061e7b77d3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:52.325849+00:00
-- url     : https://prove2.me/theorems/af98a731-84f9-5465-a878-988de66e8b80
-- title:
--   P2 M Global Theory Torsion Bound Compare sc iter   28061e7b77d3: P2 M Global Theory Torsion Bound Compare sc iter   28061e7b77d3
-- statement:
--   The P2 M Global Theory Torsion Bound Compare sc iter   28061e7b77d3 construction uses the P2 M Global Theory Torsion Bound Compare sc iter   28061e7b77d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L254-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L254-L261

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))}
  (E : EtTie W (RA LL) (RW LL) (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l))
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piS AI s))

theorem P2M_GlobalTheory_TorsionBoundCompare_sc_iter___28061e7b77d3 (j : ℕ) (hj : j ≤ s) :
    sc E ((W.φA ^ j) letπ) = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (piS AI (s - j)) := by sorry

alias «GlobalTheory».«TorsionBoundCompare».«sc_iter_π» := P2M_GlobalTheory_TorsionBoundCompare_sc_iter___28061e7b77d3
