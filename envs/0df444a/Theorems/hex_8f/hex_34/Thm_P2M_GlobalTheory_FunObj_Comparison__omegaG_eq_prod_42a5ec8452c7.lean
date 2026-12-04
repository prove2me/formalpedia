-- Prove2me | Theorems.hex_8f.hex_34.Thm_P2M_GlobalTheory_FunObj_Comparison__omegaG_eq_prod_42a5ec8452c7
-- name    : P2M_GlobalTheory_FunObj_Comparison__omegaG_eq_prod_42a5ec8452c7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:32:59.884563+00:00
-- url     : https://prove2.me/theorems/8f340564-d712-5282-bfab-3012b3d5e741
-- title:
--   P2 M Global Theory Fun Obj Comparison  omega G eq prod 42a5ec8452c7: P2 M Global Theory Fun Obj Comparison  omega G eq prod 42a5ec8452c7
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  omega G eq prod 42a5ec8452c7 construction uses the P2 M Global Theory Fun Obj Comparison  omega G eq prod 42a5ec8452c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L507-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L507-L524

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
open Classical

theorem P2M_GlobalTheory_FunObj_Comparison__omegaG_eq_prod_42a5ec8452c7 {a b r t j : ℕ} (hr : r ≤ a) (Pg Q : Finset (Pl D.host.E))
    (χ : ℕ → ∀ w : Pl D.host.E, (kP w)ˣ →* ℂˣ) (ξ : ∀ w : Pl D.host.E, (kP w)ˣ →* ℂˣ)
    (y : ∀ w : Pl D.host.E, Matrix (Fin b) (Fin a) (kP w)) (f : Pl D.host.E → ℂ)
    (h0 : ∀ w ∈ Pg, f w ≠ 0 → LowZero a (y w) ∧ ∃ g, TopCond t hr (y w) g)
    (h1 : ∀ w ∈ Pg, LowZero a (y w) → ∀ g, TopCond t hr (y w) g →
      f w = (∏ c ∈ Finset.range j, (χ (c + 1) w (dBlk (blkOf r t) (c + 1) g) : ℂ)) *
        (χ (j + 1) w (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹) :
    omegaG (Formalism.IndefR.Lev.datY a r t j hr Pg Q (LevelP.triv _ _ _) χ ξ .B) (χ (j + 1)) y = ∏ w ∈ Pg, f w := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«omegaG_eq_prod» := P2M_GlobalTheory_FunObj_Comparison__omegaG_eq_prod_42a5ec8452c7
