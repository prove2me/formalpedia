-- Prove2me | Theorems.hex_a9.hex_56.Thm_GlobalTheory_NL_ExtLattice_X_pow_dvd_entry_of_fintype
-- name    : GlobalTheory.NL.ExtLattice.X_pow_dvd_entry_of_fintype
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:37:30.602259+00:00
-- url     : https://prove2.me/theorems/a956f051-20b1-5adf-a419-cede9392f683
-- title:
--   Ext Lattice: X pow dvd entry of fintype
-- statement:
--   The Ext Lattice construction uses the X pow dvd entry of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemWachModuleOfXPowSmulFrobeniusGamma.lean#L227-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemWachModuleOfXPowSmulFrobeniusGamma.lean#L227-L255

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonOfWachBasis
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_6f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachModuleOfXPowSmulFrobeniusGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ExtLattice
set_option maxHeartbeats 1600000

theorem GlobalTheory.NL.ExtLattice.X_pow_dvd_entry_of_fintype (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l)
    (s : ℕ) (LL : FinExt l) (h : Good K s LL) {ι : Type} [Fintype ι] [DecidableEq ι] (a m m' : ℕ)
    (B G G₁ Pm P₁ P₁' : Matrix ι ι (AA K LL))
    (hG : ∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : AA K LL)})
    (hG₁ : ∀ i j, (G₁ - 1) i j ∈ Ideal.span {(letπ : AA K LL)})
    (hγ : ((HW l).W K s LL h).X ^ a • (G * B.map (((HW l).W K s LL h).γA ((HW l).W K s LL h).gam)) =
      (((HW l).W K s LL h).γA ((HW l).W K s LL h).gam ((HW l).W K s LL h).X ^ a) • (B * G₁))
    (hP : P₁ * P₁' = (((HW l).W K s LL h).Q ^ m') • (1 : Matrix ι ι (AA K LL)))
    (hφ : Pm * B.map ((HW l).W K s LL h).φA = (((HW l).W K s LL h).Q ^ m) • (B * P₁)) :
    ∀ i j, ((HW l).W K s LL h).X ^ a ∣ B i j := by sorry
