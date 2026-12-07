-- Prove2me | Theorems.hex_b0.hex_73.Thm_GlobalTheory_FinComm_VacLaw_pure_update_add_at
-- name    : GlobalTheory.FinComm.VacLaw.pure_update_add_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:46.067574+00:00
-- url     : https://prove2.me/theorems/b07375c4-40a5-5939-9d9f-f4d51b0e9a32
-- title:
--   Vac Law: pure update add at
-- statement:
--   The Vac Law construction uses the pure update add at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepLatticeScalarAction.lean#L69-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepLatticeScalarAction.lean#L69-L84

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_59.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorMemSchwartzAdelicStatement
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_94.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeScalarAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.VacLaw
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.FinComm.VacLaw.pure_update_add_at (f : SInf F κ) (φ : ∀ u : Pl F, (κ → Fv F u) → ℂ) (v : Pl F) (x z : κ → AF F)
    (hz : At (evFin F v) z) :
    pure f (Function.update φ v fun _ => 1) (x + z) = pure f (Function.update φ v fun _ => 1) x := by sorry
