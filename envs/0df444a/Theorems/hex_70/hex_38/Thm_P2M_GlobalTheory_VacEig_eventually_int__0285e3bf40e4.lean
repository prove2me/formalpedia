-- Prove2me | Theorems.hex_70.hex_38.Thm_P2M_GlobalTheory_VacEig_eventually_int__0285e3bf40e4
-- name    : P2M_GlobalTheory_VacEig_eventually_int__0285e3bf40e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:16.246148+00:00
-- url     : https://prove2.me/theorems/70385082-bc13-546f-9a18-136e2c1ad863
-- title:
--   P2 M Global Theory Vac Eig eventually int  0285e3bf40e4: P2 M Global Theory Vac Eig eventually int  0285e3bf40e4
-- statement:
--   The P2 M Global Theory Vac Eig eventually int  0285e3bf40e4 construction uses the P2 M Global Theory Vac Eig eventually int  0285e3bf40e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumEigenAtAllPlaces.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumEigenAtAllPlaces.lean#L26-L28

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

theorem P2M_GlobalTheory_VacEig_eventually_int__0285e3bf40e4 (x : κ → AF F) :
    ∀ᶠ u in cofinite, ∀ i, evFin F u (x i) ∈ u.adicCompletionIntegers F := by sorry

alias «GlobalTheory».«VacEig».«eventually_int'» := P2M_GlobalTheory_VacEig_eventually_int__0285e3bf40e4
