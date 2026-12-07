-- Prove2me | Theorems.hex_52.hex_b1.Thm_GlobalTheory_ShiftLocConst_exists_locLin
-- name    : GlobalTheory.ShiftLocConst.exists_locLin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:46:01.046821+00:00
-- url     : https://prove2.me/theorems/52b15621-a097-5f85-baa5-ede31a4165c4
-- title:
--   Shift Loc Const: exists loc Lin
-- statement:
--   The Shift Loc Const construction uses the exists loc Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBSchwartzBruhatLattice.lean#L29-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBSchwartzBruhatLattice.lean#L29-L50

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

theorem GlobalTheory.ShiftLocConst.exists_locLin {V : Type} [AddCommGroup V] [Module (AF F) V] {Bf : V → V → AF F} {κ : Type} [Fintype κ]
    (co : Darboux Bf κ) (v : Pl F) (g : AE F E →ₗ[AF F] V) :
    ∃ T : Fv F v ⊗[F] E →ₗ[Fv F v] (κ → Fv F v) × (κ → Fv F v),
      ∀ z, T (compFin F E v z) = GlobalTheory.LatVac.locCo co v (g z) := by sorry
