-- Prove2me | Theorems.hex_bd.hex_76.Thm_GlobalTheory_ShiftLocConst_exists_open_of_isotropic
-- name    : GlobalTheory.ShiftLocConst.exists_open_of_isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:46:02.057845+00:00
-- url     : https://prove2.me/theorems/bd767226-1761-52c0-bbc8-deba9a81f926
-- title:
--   Shift Loc Const: exists open of isotropic
-- statement:
--   The Shift Loc Const construction uses the exists open of isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBSchwartzBruhatLattice.lean#L69-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBSchwartzBruhatLattice.lean#L69-L105

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLatticeInvariantSchwartzGlobal
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzBruhatLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
open scoped GlobalTheory.VacAny
open Topology
noncomputable section
open GlobalTheory GlobalTheory.ShiftLocConst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.ShiftLocConst.exists_open_of_isotropic {V : Type} [AddCommGroup V] [Module (AF F) V] {Bf : V → V → AF F} {κ : Type} [Fintype κ]
    (co : Darboux Bf κ) (v : Pl F) (g : AE F E →ₗ[AF F] V) (hg : ∀ a b, Bf (g a) (g b) = 0) {ψ : AddChar (Fv F v) ℂ}
    (hψ : Continuous ψ) {φ : (κ → Fv F v) → ℂ} (hφ : φ ∈ SB (κ → Fv F v)) :
    ∃ Λ : AddSubgroup (Fv F v ⊗[F] E), IsOpen (Λ : Set (Fv F v ⊗[F] E)) ∧
      ∀ l l' : AE F E, compFin F E v l' - compFin F E v l ∈ Λ →
        schr ψ (GlobalTheory.LatVac.locCo co v (g l')) φ = schr ψ (GlobalTheory.LatVac.locCo co v (g l)) φ := by sorry
