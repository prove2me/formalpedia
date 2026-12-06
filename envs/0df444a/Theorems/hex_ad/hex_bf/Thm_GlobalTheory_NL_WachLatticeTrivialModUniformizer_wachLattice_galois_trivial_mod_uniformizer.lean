-- Prove2me | Theorems.hex_ad.hex_bf.Thm_GlobalTheory_NL_WachLatticeTrivialModUniformizer_wachLattice_galois_trivial_mod_uniformizer
-- name    : GlobalTheory.NL.WachLatticeTrivialModUniformizer.wachLattice_galois_trivial_mod_uniformizer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:14:52.985753+00:00
-- url     : https://prove2.me/theorems/adbfe8b3-5465-5b70-a122-701b815eda03
-- title:
--   Wach Lattice Trivial Mod Uniformizer: wach Lattice galois trivial mod uniformizer
-- statement:
--   The Wach Lattice Trivial Mod Uniformizer construction uses the wach Lattice galois trivial mod uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeGaloisTrivialModUniformizer.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeGaloisTrivialModUniformizer.lean#L12-L18

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_1b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulOfDvdRepr
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WachLatticeTrivialModUniformizer
set_option maxHeartbeats 1000000

theorem GlobalTheory.NL.WachLatticeTrivialModUniformizer.wachLattice_galois_trivial_mod_uniformizer : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), P2 D HW F := by sorry
