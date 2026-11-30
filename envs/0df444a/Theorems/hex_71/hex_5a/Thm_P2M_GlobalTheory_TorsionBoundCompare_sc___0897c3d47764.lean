-- Prove2me | Theorems.hex_71.hex_5a.Thm_P2M_GlobalTheory_TorsionBoundCompare_sc___0897c3d47764
-- name    : P2M_GlobalTheory_TorsionBoundCompare_sc___0897c3d47764
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:59:02.053365+00:00
-- url     : https://prove2.me/theorems/715a844a-4bed-557a-a641-2822f197ad5c
-- title:
--   P2 M Global Theory Torsion Bound Compare sc   0897c3d47764: P2 M Global Theory Torsion Bound Compare sc   0897c3d47764
-- statement:
--   The P2 M Global Theory Torsion Bound Compare sc   0897c3d47764 construction uses the P2 M Global Theory Torsion Bound Compare sc   0897c3d47764 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L240-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L240-L243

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

theorem P2M_GlobalTheory_TorsionBoundCompare_sc___0897c3d47764 : sc E letπ = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] inclW l (piS AI s) := by sorry

alias «GlobalTheory».«TorsionBoundCompare».«sc_π» := P2M_GlobalTheory_TorsionBoundCompare_sc___0897c3d47764
