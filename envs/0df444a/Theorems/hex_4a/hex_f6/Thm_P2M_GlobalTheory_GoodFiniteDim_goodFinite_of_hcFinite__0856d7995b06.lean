-- Prove2me | Theorems.hex_4a.hex_f6.Thm_P2M_GlobalTheory_GoodFiniteDim_goodFinite_of_hcFinite__0856d7995b06
-- name    : P2M_GlobalTheory_GoodFiniteDim_goodFinite_of_hcFinite__0856d7995b06
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:56.134513+00:00
-- url     : https://prove2.me/theorems/4af6fdd3-9b3e-58b1-b873-ba51654703fb
-- title:
--   P2 M Global Theory Good Finite Dim good Finite of hc Finite  0856d7995b06: P2 M Global Theory Good Finite Dim good Finite of hc Finite  0856d7995b06
-- statement:
--   The P2 M Global Theory Good Finite Dim good Finite of hc Finite  0856d7995b06 construction uses the P2 M Global Theory Good Finite Dim good Finite of hc Finite  0856d7995b06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFiniteOfHcFinite.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFiniteOfHcFinite.lean#L49-L54

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFiniteOfHcFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev
  Formalism.IndefR
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GoodFiniteDim
variable {D : D7}

theorem P2M_GlobalTheory_GoodFiniteDim_goodFinite_of_hcFinite__0856d7995b06 (D : D7)
    (h : ∀ θ (j : ℕ), 1 ≤ j → j ≤ D.R.m → ∀ (M : GlobalTheory.IndefiniteRowSideFullHecke.GoodReductionModelReading.ModelW D j) J χ, HCFinite θ M J χ) :
    GlobalTheory.HeckeOrthSum.GoodFinite D := by sorry

alias «GlobalTheory».«GoodFiniteDim».«goodFinite_of_hcFinite'» := P2M_GlobalTheory_GoodFiniteDim_goodFinite_of_hcFinite__0856d7995b06
