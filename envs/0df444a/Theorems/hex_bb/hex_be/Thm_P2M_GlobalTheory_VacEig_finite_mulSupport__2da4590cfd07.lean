-- Prove2me | Theorems.hex_bb.hex_be.Thm_P2M_GlobalTheory_VacEig_finite_mulSupport__2da4590cfd07
-- name    : P2M_GlobalTheory_VacEig_finite_mulSupport__2da4590cfd07
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:05.85721+00:00
-- url     : https://prove2.me/theorems/bbbe20fb-8929-5999-92dd-bac4930c925f
-- title:
--   P2 M Global Theory Vac Eig finite mul Support  2da4590cfd07: P2 M Global Theory Vac Eig finite mul Support  2da4590cfd07
-- statement:
--   The P2 M Global Theory Vac Eig finite mul Support  2da4590cfd07 construction uses the P2 M Global Theory Vac Eig finite mul Support  2da4590cfd07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumEigenAtAllPlaces.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumEigenAtAllPlaces.lean#L30-L36

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocalStatement
import Definitions.hex_03.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenAtAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.VacEig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_VacEig_finite_mulSupport__2da4590cfd07 (φ : ∀ u : Pl F, (κ → Fv F u) → ℂ) (hφ : ∀ᶠ u in cofinite, φ u = indO u)
    (x : κ → AF F) : (Function.mulSupport fun u => φ u (fun i => evFin F u (x i))).Finite := by sorry

alias «GlobalTheory».«VacEig».«finite_mulSupport'» := P2M_GlobalTheory_VacEig_finite_mulSupport__2da4590cfd07
