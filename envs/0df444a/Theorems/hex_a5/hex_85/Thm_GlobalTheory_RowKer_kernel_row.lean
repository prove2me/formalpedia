-- Prove2me | Theorems.hex_a5.hex_85.Thm_GlobalTheory_RowKer_kernel_row
-- name    : GlobalTheory.RowKer.kernel_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:25:33.013968+00:00
-- url     : https://prove2.me/theorems/a585f377-4f10-5593-9217-406e4c058863
-- title:
--   Row Ker: kernel row
-- statement:
--   The Row Ker construction uses the kernel row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PureTensorOPerm.lean#L95-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PureTensorOPerm.lean#L95-L121

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
import Definitions.hex_5e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunOfMemCusp
import Definitions.hex_54.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunTransportS
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFinVecOfDual
import Definitions.hex_9d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFiniteDatumOfHomLatticeCosetSelfDualStatement
import Definitions.hex_91.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorOPerm
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowKer
open GlobalTheory.GridJoin

theorem GlobalTheory.RowKer.kernel_row : ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R),
    IsSelfDualC (Yc D 0) (R.ΛY 0) → ch.W.Over R → ∀ (G : GlobalTheory.Grid.GridPre R), G.Is → GlobalTheory.GridJoin.Match G ch.W →
    ∀ (ρ : ch.G.RealVec) (Φ : ch.G.Datum) (i : Fin D.R.m), ∃ f,
      GlobalTheory.Grid.IsFinVec R.ψ R.θ true (G.V ((i : ℕ) + 1) 0) (G.V i 0) f ∧ ∃ p,
        HEq (fun h g => thetaKO (G.X i 0).ω h g (GlobalTheory.Grid.fock R.ψ R.θ true (G.V ((i : ℕ) + 1) 0) (G.V i 0) f p))
          (fun h g => ch.W.kerA (.right (i : ℕ) 0) (ch.W.datum ρ Φ i) g h) := by sorry
